# Adjoint Logic (`ADJE`) Lean 4 Architecture & Usage Notes

Overview of the current `Context`-based (hybrid binary tree + list) ADJE formalization with mode-dependent operator restrictions.

---

## 1. File Structure & Dependencies

```text
Mode.lean ──▶ Formula.lean ──▶ Context.lean ─┬──▶ Perm.lean
                                              └──▶ tmp.lean
```

- [Mode.lean](Mode.lean): Structural labels `StLabel`, monotone structural-rule map `σ` (`HasSigma`), mode-indexed allowed operators `𝒪` / `Allow`, and concrete `LNLMode`
- [Formula.lean](Formula.lean): Mode-dependent formulas `Formula`, well-founded subformula relation `SubFormula` (`≺ᶠ`)
- [Context.lean](Context.lean): Hybrid context `Context`, independence `≥ᶜ`, `Extract`, `Split`, `IsEmpty`, `IsOne`
- [Perm.lean](Perm.lean): Context permutation `Perm` (`~ᶜ`) and automated solver `AutoPerm` / `autoPerm`
- [tmp.lean](tmp.lean): Prototype `Derivation` (`⇒`, all 21 ADJE rules) and `cons_n` decomposition tests
- `wipe/`: Legacy `List`-based implementation (archived reference)

---

## 2. Module Specifications & Key Operations

### `Mode.lean`
- **Structural rules per mode**:
  - `StLabel`: structural rule labels `𝒲` (Weakening) and `𝒞` (Contraction)
  - `HasSigma`: monotone function `σ : M →o Finset StLabel` assigning allowed structural rules to each mode
- **Allowed operators**:
  - `OpSet`: `Bool` table for each connective (`atom`, `imp`, `tensor`, `one`, `plus`, `zero`, `with_`, `top`, `up`, `down`), defaulting to `false`
  - `HasOperator`: `𝒪 : M → OpSet` (no monotonicity assumed)
  - `Allow (b : outParam Bool) : Prop` with `instance : Allow true := ⟨rfl⟩`
    - On concrete modes (`L`, `U`, etc.), `Allow (𝒪 L).imp` resolves automatically via `inferInstance`, while disallowed operators (`false`) are rejected at compile time.
- **`LNLMode`**: `L ≤ U`, `σ L = ∅`, `σ U = {𝒲, 𝒞}`. Currently `𝒪 L` enables everything except `down`, while `𝒪 U` only enables `{ down := true }`.

### `Formula.lean`
- **`Formula : M → Type`** (`[Preorder M] [HasOperator M]`):
  - Each constructor carries a named `[atom : Allow (𝒪 m).atom]`, `[imp : ...]`, ..., `[down : Allow (𝒪 m).down]` parameter.
  - On concrete modes, formulas like `p.Imp q` or `.Atom "p"` can be constructed without passing explicit proof terms.
- **`MFormula M := Σ m : M, Formula m`**
- **Derived connectives**: `Plus_n`, `With_n` (require both `zero`/`plus` or `top`/`with_` since the list may be empty)
- **Subformulas & termination**:
  - `SubFormula` (`≺ᶠ`), `acc_subFormula`, `wf_subFormula`, `instWFSubFormula : WellFoundedRelation (MFormula M)`
  - Recursive definitions can use `termination_by (⟨m, φ⟩ : MFormula ...)` with `decreasing_by all_goals constructor`.

### `Context.lean`
- **`Context α`**: `empty | cons x Γ | join Γ₁ Γ₂`
  - Notations: `ctx[a, b, ...]`, `x ::ᶜ Γ` (prec `67`), `Γ₁ ++ᶜ Γ₂` (prec `65`)
  - `ctx[...]` is a macro expanding directly to `.cons` / `.empty`, so typeclass synthesis works natively.
- **`cons_n n x Γ := .join (rep n x) Γ`**:
  - Preserves an explicit `.join` boundary between the repeated formula `x^n` (for `Multicut`) and the remaining context `Γ`.
  - `AllEq`, `allEq_rep`, `allEq_extract`, and `allEq_split` preserve element equality on the `x^n` side across `Extract` and `Split`.
- **Context predicates & operations**:
  - `DoI` (`Γ ≥ᶜ k`): every element in `Γ` has mode `≥ k` (requires `[HasOperator M]` because it uses `MFormula M`)
  - `Extract x Γ Γ'`: `class inductive` single-element extraction (`head | tail | left | right`) with `outParam` remainder `Γ'` (auto-synthesized)
  - `Split L R Γ`: `inductive` boundary-preserving context partition across `.join` (passed explicitly)
  - `IsEmpty Γ` / `IsOne x Γ`: `class inductive` witnesses for `One_R` / `Identity` (auto-synthesized)

### `Perm.lean`
- **`Perm` (`Γ₁ ~ᶜ Γ₂`, prec `50`)**: Structural permutation equivalence defined directly on `Context` (without going through `toList`).
- **Combinators**: `cons_swap`, `cons_move_right`, `cons_move_left`, `ofIsEmpty`, `ofExtract`, `join_swap_left`, `join_swap_mid`
- **`autoPerm` (`AutoPerm`)**: Synthesizes `~ᶜ` proofs automatically for both concrete contexts (via `ExtractCtx`) and abstract variable patterns (e.g., `x ::ᶜ (Δ ++ᶜ Γ) ~ᶜ Δ ++ᶜ (x ::ᶜ Γ)`).

### `tmp.lean`
- **`Derivation` (`Γ ⇒ A`, prec `45`)**: All 21 ADJE rules.
  - All 18 connective/shift rules (everything except `Identity`, `Weakening`, `Contraction`) carry named `[plus : Allow (𝒪 m).plus]` etc. constraints.
- **`cons_n` decomposition**:
  - Pattern matching `Derivation (cons_n (n + 1) ⟨m, φ⟩ Γ₂) C` separates `.left` (Principal) from `.right` (Commutative) cleanly.

---

## 3. Lean 4 Pitfalls & Idioms

1. **Multiple `Allow` hypotheses in scope (`outParam` collision)**
   - Because `Allow (b : outParam Bool)` hides its argument during lookup and commits to the first (most recent) local `Allow` hypothesis, functions with two or more `Allow` assumptions (such as `Plus_n` and `With_n`) will pick the wrong one unless passed explicitly.
   - Workaround: Pass named arguments explicitly, e.g., `.Zero (zero := zero)` and `Plus_n (zero := zero) rest`.

2. **`Allow` synthesis inside `match` patterns**
   - Lean 4 also runs typeclass resolution for `[...]` parameters inside `match` patterns. When matching on `Formula` or `Derivation` for a polymorphic mode `m : M`, use one of:
     - **Named wildcard `(_ := _)`**: `| .Atom (atom := _) _ =>`, `| .Plus_L (plus := _) ... =>` (recommended)
     - **`@` pattern**: `| @Atom _ _ _ _ _ p =>` (useful in recursive `def`s like `toString` where structural recursion is needed)
     - **Tactic mode (`cases` / `induction`)**: works cleanly for proofs (`theorem`) and `decEq` without triggering typeclass search (note: `by cases` inside recursive `def`s breaks Lean's structural recursion check).

3. **Unresolved `?m` in `apply` with named arguments**
   - Writing `apply Tensor_R (sp := ...)` elaborates `Tensor_R` before unifying with the goal, leaving `m` as an unresolved metavariable `?m` when searching for `Allow (𝒪 ?m).tensor`.
   - Workaround: Supply `(m := L)` (or an argument that fixes `m`, such as `A`), e.g. `apply Tensor_R (m := L) (sp := ...)`.
