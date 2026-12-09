# Adjoint Logic (`ADJE`) Lean 4 Formalization — Overview & Notes

Overview of the current **`Multiset`-based, constructive (`Type`-valued)** ADJE formalization with mode-dependent operator restrictions, computable list extraction (`Derivation.getList`), structural well-foundedness (`SubDerivation`), and the `Multicut` proof skeleton.

---

## 1. File Structure & Dependencies

```text
Mode.lean ──▶ Formula.lean ──▶ ADJE.lean ─┬──▶ Multicut.lean
                                           └──▶ ADJE_example.lean
```

- [Mode.lean](Mode.lean): Structural labels `StLabel` (`𝖶`, `𝖢`), monotone structural-rule map `σ` (`HasSigma`), mode-indexed allowed operators `𝒪` / `Allow`, and the concrete `LNLMode` (`L ≤ U`).
- [Formula.lean](Formula.lean): Mode-dependent formulas `Formula : M → Type`, bundled `MFormula M`, decidable equality `decEq`, list independence `DoI` (`≥ₘ`), `ToString` instances, and well-founded subformula relation `SubFormula` (`≺ᶠ`).
- [ADJE.lean](ADJE.lean): `Multiset`-based `Derivation` (`⇒`, all 21 ADJE rules in `Type`), computable context-list extractor `Derivation.getList` with soundness `getList_eq`, proved generalized structural rules `Weakening'` / `Contraction'`, and structural subderivation relation `SubDerivation` (`≺ᴰ`) with pure structural well-foundedness (`acc_subDerivation`, `wf_subDerivation`, `instWFSubDerivation`). **100% `sorry`-free.**
- [ADJE_example.lean](ADJE_example.lean): Concrete derivations in `LNLMode` and `#eval` tests for `Derivation.getList`.
- [Multicut.lean](Multicut.lean): Admissibility of Multicut (Theorem 3.1.1) — `cons_n`, `μ` lemmas, `Contraction_n`, dispatch helpers (`RuleKind`, `leftPrincipal`, `actsOnCut`, `OpKind`, `leftOpKind`), lexicographic order `≺ᶜᵘᵗ`, unified `CutIH`, 3 proved case lemmas (`weakening`, `identity`, `structural`), 3 case skeletons (`left_commutative`, `right_commutative`, `principal`), and the verified top-level `Multicut` dispatcher with `termination_by` / `decreasing_by`.
- Archived experiments (not imported by the current build):
  - `wipe/`: Original `List` + `Extract` + `PermList` prototype.
  - `wipe2/`: `Context` (hybrid binary tree + list) + `ConsN` prototype.
  - `List+Perm/`: `List` + external `Exchange` + `PermList.track` + `Multicut` skeleton prototype.

---

## 2. Module Specifications

### `Mode.lean`
- **Structural rules per mode**:
  - `StLabel`: `W` (Weakening) and `C` (Contraction), with sans-serif notations `𝖶` (`U+1D5B6`) and `𝖢` (`U+1D5A2`) so that `\McC` (`𝒞`) remains free for `MFormula` conclusion variables.
  - `HasSigma`: monotone order homomorphism `σ : M →o Finset StLabel`.
- **Mode-dependent operators**:
  - `OpSet`: `Bool` flags for `atom`, `imp`, `tensor`, `one`, `plus`, `zero`, `with_`, `top`, `up`, `down` (all defaulting to `false`).
  - `HasOperator`: `𝒪 : M → OpSet` (not required to be monotone).
  - `Allow (b : outParam Bool) : Prop` with `instance : Allow true := ⟨rfl⟩`.
- **`LNLMode`**:
  - `L ≤ U`, `σ L = ∅`, `σ U = {𝖶, 𝖢}`.
  - `𝒪 L` enables all connectives except `up` (`atom`, `imp`, `tensor`, `one`, `plus`, `zero`, `with_`, `top`, `down`); `𝒪 U` enables only `up`.

### `Formula.lean`
- **`Formula : M → Type`** (`[Preorder M] [HasOperator M]`):
  - Each constructor carries its named `[op : Allow (𝒪 m).op]` constraint.
- **`MFormula M := Σ m : M, Formula m`**
- **Decidable equality**: `decEq` / `DecidableEq (Formula m)` (requires `[DecidableEq M]`, automatically yielding `DecidableEq (MFormula M)`).
- **Pretty printing (`ToString`)**:
  - `Formula.toString` / `toStringAux`: omits internal mode annotations and outer parentheses (e.g., `p ⊗ (q ⊕ r)`).
  - `ToString (MFormula M)`: displays shifts as `↑ A : (k→m)` / `↓ A : (l→m)` and other formulas as `A : m` (e.g., `[↑ r : (L→U), p ⊗ (q ⊕ r) : L]`).
- **Well-founded subformula order**: `SubFormula` (`≺ᶠ`), `acc_subFormula`, `wf_subFormula`, `instWFSubFormula : WellFoundedRelation (MFormula M)`.

### `ADJE.lean`
- **Variable naming convention**:
  - `Formula m` variables use plain `A`, `B`.
  - `MFormula M` variables use mathematical script `𝒜`, `ℬ`, `𝒞` (`\McA`, `\McB`, `\McC`).
- **Context independence**: `MDoI` (`Γ ≥ₘ k ↔ ∀ 𝒜 ∈ Γ, 𝒜.1 ≥ k`) for `Multiset (MFormula M)`.
- **`Derivation : Multiset (MFormula M) → MFormula M → Type`** (`Γ ⇒ 𝒞`, prec `45`):
  - All 21 ADJE rules live in `Type` (no `Prop` erasure).
  - Context-splitting rules `Tensor_R` and `Imp_L` take `(Φ₁ Φ₂ : Multiset (MFormula M))` **explicitly**.
  - Zero-premise rules `Zero_L` and `Top_R` take `(Γ : List (MFormula M))` **explicitly** (see Section 3).
- **`Derivation.getList` & `getList_eq`** (`[DecidableEq M]`, **proved, `sorry`-free**):
  - Structurally recursive function `(Γ ⇒ 𝒞) → List (MFormula M)` that extracts a concrete `List` representative of `Γ` purely from the derivation tree, without `Quot.out` or `Classical.choice` (`#eval`-computable).
  - `getList_eq : (𝒟.getList : Multiset (MFormula M)) = Γ` proves soundness across all 21 rules.
- **Generalized structural rules (proved, `sorry`-free)**:
  - `Derivation.Weakening'` and `Derivation.Contraction'` take `(Γ₁ : List (MFormula M))` and are proved constructively by `List` induction.
- **Well-founded subderivation order (proved, `sorry`-free)**:
  - `MDerivation M := Σ (Γ : Multiset (MFormula M)) (𝒞 : MFormula M), Derivation Γ 𝒞`
  - `SubDerivation` (`≺ᴰ`), `acc_subDerivation`, `wf_subDerivation`, `instWFSubDerivation : WellFoundedRelation (MDerivation M)`
  - Proved by pure structural induction on `𝒟` via the non-recursive immediate-premise projection `MDerivation.premises` (without relying on `Derivation.size` or `Nat`).

### `ADJE_example.lean`
- Basic derivations in `LNLMode` (`Identity`, `Plus`, `Tensor`, `Imp`, `Contraction` on `↑A`, `Weakening`, `Down`).
- `#eval` tests for `Derivation.getList` (`ex_dist_top`, `ex_zero_unit`, `ex_top_unit`).

### `Multicut.lean`
- **Core definitions & helpers**:
  - `cons_n n 𝒜 Γ`: `n` copies of `𝒜` prepended (`::ₘ`) to `Γ`, plus `cons_n_zero : cons_n n 𝒜 Γ = 0 → Γ = 0`.
  - `mu` (`μ`): `{n | (n = 0 ∧ 𝖶 ∈ σ m) ∨ n = 1 ∨ (n ≥ 2 ∧ 𝖢 ∈ σ m)}`, with `iff_zero`, `iff_one`, `mu_one`, `iff_two`, `mu_more_than_two`, and `contraction_of_mu`.
  - `Contraction_n (n : ℕ) (h : n + 1 ∈ μ 𝒜.1)`: contracts `cons_n (n + 1) 𝒜 Γ` down to `𝒜 ::ₘ Γ` without requiring caller-side case analysis on `n`.
- **Rule dispatch & match-pruning helpers**:
  - `RuleKind` (`id | struct | left | right`) and `Derivation.ruleKind`: top-level classification of the last rule.
  - `Derivation.leftPrincipal : (Γ ⇒ 𝒞) → Option (MFormula M)`: returns `some φ` for the active left formula of a left/structural rule, or `none` for identity/right rules.
  - `Derivation.actsOnCut (ℰ : Γ ⇒ 𝒞) (𝒜 : MFormula M) : Prop := ℰ.leftPrincipal = some 𝒜`: `Prop` abbreviation (automatically decidable under `[DecidableEq M]`) used to dispatch `structural`/`principal` vs `right_commutative`. Simplifies directly via `simp` to `φ = 𝒜` / `φ ≠ 𝒜`.
  - `OpKind`, `MFormula.opKind`, `Derivation.leftOpKind`, and `leftOpKind_of_actsOnCut`: flat connective tag (no `Option`/`Sigma` wrapper) so `match ℰ` inside `principal` automatically prunes all mismatched `(right, left)` pairs.
- **Unified higher-order IH (`CutIH 𝒟 ℰ`)**:
  - Lexicographic order `≺ᶜᵘᵗ`: `Prod.Lex SubFormula (Prod.Lex SubDerivation SubDerivation)`.
  - `CutIH (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Γ₂ ⇒ 𝒞)` takes an **arbitrary** context `Γ₂` on `ℰ` (not fixed to `cons_n n 𝒜 Γ₂`) so `generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ ... ih` stays well-typed.
  - Keeps recursion and `termination_by` solely inside `Multicut`.
- **Case lemmas & `Multicut` dispatcher**:
  - **Proved (`sorry`-free)**:
    - `weakening` (`n = 0`): uses `𝒟.getList`, `getList_eq 𝒟`, and `Weakening'`.
    - `identity` (`n + 1`): uses `Contraction_n` (`𝒟 = Identity`) and `Multiset.singleton_eq_cons_iff` + `cons_n_zero` (`ℰ = Identity`).
    - `structural` (`n + 1`): handles `Weakening` (`n + 1 → n`) and `Contraction` (`n + 1 → n + 2`) on `𝒜` in `ℰ`.
  - **Match skeletons ready (`sorry` bodies remaining)**:
    - `left_commutative` (`𝒟` structural 2 cases + left 9 cases)
    - `right_commutative` (`ℰ` right 9 cases + non-cut structural 2 cases + non-cut left 9 cases)
    - `principal` (`set_option maxHeartbeats 400000 in`, two-stage `match 𝒟` → `match ℰ` covering the 9 matching principal pairs; `Top_R` discharged automatically)
  - **`def Multicut` (verified)**: dispatches on `match n` → `match 𝒟.ruleKind, ℰ.ruleKind` → `if ℰ.actsOnCut 𝒜`, terminating on `(𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨cons_n n 𝒜 Γ₂, 𝒞, ℰ⟩)` with `decreasing_by exact h_dec`.

---

## 3. Design Caveats & Known Issues

### 1. Explicit `List` witness in `Zero_L` and `Top_R`
Unlike all other rules, `Zero_L` and `Top_R` have **no premise derivations** yet allow an arbitrary side context `Γ`:
```lean
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {𝒞 : MFormula M} (Γ : List (MFormula M)) :
  Derivation (⟨m, Zero⟩ ::ₘ Γ) 𝒞
| Top_R {m : M} [top : Allow (𝒪 m).top] (Γ : List (MFormula M)) :
  Derivation Γ ⟨m, Top⟩
```
- **Why**: `Multiset` is a quotient of `List` (`Quot`), so extracting a `List` from an arbitrary `Γ : Multiset` requires `Quot.out` (`Classical.choice`), breaking computability (`noncomputable`). Carrying `(Γ : List (MFormula M))` in `Zero_L` and `Top_R` keeps `Derivation.getList` choice-free and `#eval`-computable.
- **Trade-off**: Callers supply a concrete `List` when applying `Zero_L` or `Top_R` (e.g., `Top_R (m := L) [⟨U, ...⟩, ⟨L, ...⟩]`), and two derivations differing only in the order of that `List` are distinct terms in `Type`.

### 2. Why `Weakening'` / `Contraction'` take `List` instead of `Multiset`
- `Multiset.induction` only eliminates into `Prop`, whereas `Derivation` lives in `Type`. Eliminating `Quot` into `Type` would require proving `Weakening h₁ (Weakening h₂ 𝒟) = Weakening h₂ (Weakening h₁ 𝒟)`, which is false for syntax trees.
- Therefore `Weakening'` and `Contraction'` take `(Γ₁ : List (MFormula M))` and induct on `Γ₁`. Inside `Multicut`, whenever a `Multiset` context `Γ₁` needs weakening or contraction, we already have `𝒟 : Γ₁ ⇒ 𝒜`, so we pass `𝒟.getList` and rewrite with `getList_eq 𝒟`.

### 3. Current Incomplete Pieces
- **3 remaining `Multicut` case lemmas** in [Multicut.lean](Multicut.lean):
  - `left_commutative` (11 `match` arms, `sorry`)
  - `right_commutative` (20 `match` arms, `sorry`; `Tensor_R` and `Imp_L` will use computable `Multiset.count`-based splitting of `cons_n (n + 1) 𝒜 Γ₂ = Φ₁ + Φ₂`)
  - `principal` (9 principal pair arms, `sorry`; `Top_R` already closed)
- (`ADJE.lean`, `weakening`, `identity`, `structural`, and the top-level `Multicut` dispatcher/termination are all `sorry`-free.)

### 4. Lean 4 Pitfalls & Workarounds
1. **Early `Allow (𝒪 ?m).op` synthesis (`outParam`)**:
   - Because `Allow (b : outParam Bool)` has only an `outParam`, Lean runs typeclass synthesis immediately whenever explicit arguments are supplied before `m` is unified from the goal (affecting `Tensor_R`, `Imp_L`, `Zero_L`, `Top_R`).
   - **Workaround**: Pass `(m := L)` explicitly, e.g., `refine Tensor_R (m := L) {⟨L, B⟩} {⟨L, A⟩} ?_ ?_` or `exact Zero_L (m := L) []`.
2. **Multiple `Allow` hypotheses in scope**:
   - `outParam` commits to the first local `Allow` hypothesis (e.g., in `Plus_n` / `With_n`). Pass named instances explicitly such as `.Zero (zero := zero)`.
3. **`Allow` synthesis inside `match` patterns**:
   - For a polymorphic mode `m : M`, bind the `Allow` parameter as a named wildcard: `| .Plus_L (plus := _) ... =>`.
4. **Propositional `Multiset` equality (`cons_swap`, `pair_comm`, `rfl`)**:
   - `Multiset` commutativity is propositional (`Quot.sound`), not definitional, so `apply` / `refine` needs rewriting when the active formula is not syntactically at the head.
   - `{a, b}` parses as `insert a {b}`, not syntactically `a ::ₘ b ::ₘ 0`; use `rw [Multiset.pair_comm]` (for pairs) or `change (a ::ₘ b ::ₘ 0) ⇒ _` before `rw [Multiset.cons_swap]`.
   - Derivations built with `rw [Multiset.cons_swap]` contain `Quot.sound` casts: `#eval` erases `Prop` equalities and computes cleanly, while kernel `rfl` can get stuck on those casts.
5. **Dependent elimination on `SubDerivation` over `Multiset`**:
   - Direct `cases h` on `h : y ≺ᴰ ⟨Γ, 𝒞, 𝒟⟩` fails because Lean tries to unify the first Sigma field (`Quot.mk` vs `Quot.lift`) before checking constructor clash on `𝒟`.
   - **Workaround**: Factor through `subDerivation_mem_premises : x ≺ᴰ y → x ∈ y.premises` (where `y` is a free variable) and then induct on `𝒟`.
6. **Section `variable`s in recursive definitions**:
   - Lean 4 treats section `variable`s as fixed across recursive calls. Thus `def Multicut` must declare varying parameters `{n : Nat} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}` directly in its own header rather than inheriting them from `variable`.
7. **Dot notation on `Top` / `Zero`**:
   - `Top.With pL` / `Zero.Plus pL` collides with the `Top` / `Zero` typeclasses. Use `Formula.With .Top pL` / `Formula.Plus Zero pL`.
8. **Overloaded `≥ₘ` notation**:
   - `≥ₘ` is declared both in [Formula.lean](Formula.lean) (for `List`, `DoI`) and in [ADJE.lean](ADJE.lean) (for `Multiset`, `MDoI`). Annotate `{Γ₁ Γ₂ : Multiset (MFormula M)}` where needed to avoid ambiguity.
9. **Generalizing `cons_n (n + 1) 𝒜 Γ₂` before matching on `ℰ`**:
   - Direct `match ℰ` on `ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞` fails due to `Quot` dependent elimination; always run `generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ ... ih` first.
   - This requires `CutIH` to accept an arbitrary context `(ℰ : Γ₂ ⇒ 𝒞)` rather than fixing `cons_n n 𝒜 Γ₂`.
10. **Heartbeat cost of nested vs parallel `match` in `principal`**:
    - Parallel `match 𝒟, ℰ` over two 21-constructor inductives expands a single 21×21 = 441-branch matcher before pruning (~1.3M–1.4M heartbeats; measured `1,333,699`).
    - Two-stage `match 𝒟` → `match ℰ` prunes `𝒟` from 21 to 9 branches first, totaling 21 + 9×21 = 210 branches (~270k–290k heartbeats; measured `281,585`, passing comfortably with `set_option maxHeartbeats 400000 in`).
11. **`subst` variable direction & `n'` inference in `CutIH`**:
    - Given `h_cut : φ = 𝒜`, use `subst φ` (not `subst h_cut`) so `𝒜` is preserved instead of replaced by `φ` (or an inaccessible `𝒜✝`).
    - When invoking `ih` with `n' = n + 2`, either pass `have h_mu' : n + 2 ∈ μ 𝒜.1 := ...` upfront or specify `(n' := n + 2)`, since Lean does not reverse-unify `cons_n ?n' 𝒜 Γ₂` against `𝒜 ::ₘ 𝒜 ::ₘ cons_n n 𝒜 Γ₂`.

---

## 4. VS Code Unicode Input Configuration

Custom Unicode shortcuts for `vscode-lean4` are configured in `.vscode/settings.json` under **`lean4.input.customTranslations`**.

> **Important**: `vscode-lean4` automatically prepends the `\` leader when triggering abbreviations. Do **not** include a leading `\\` in the JSON key (writing `"\\weak"` would require typing `\\weak` twice).

### Recommended `.vscode/settings.json`
```json
{
    "lean4.input.customTranslations": {
        "weak": "𝖶",
        "cont": "𝖢",
        ">=m": "≥ₘ",
        "::m": "::ₘ",
        "<f": "≺ᶠ",
        "<D": "≺ᴰ",
        "<cut": "≺ᶜᵘᵗ"
    }
}
```

### Quick Reference

| Symbol | Meaning | Input (in VS Code) | Source |
|---|---|---|---|
| `𝖶` | `StLabel.W` (Weakening) | `\weak` | Custom (`settings.json`) |
| `𝖢` | `StLabel.C` (Contraction) | `\cont` | Custom (`settings.json`) |
| `≥ₘ` | Mode independence (`DoI` / `MDoI`) | `\>=m` | Custom (`settings.json`) |
| `::ₘ` | `Multiset.cons` | `\::m` | Custom (`settings.json`) |
| `≺ᶠ` | `SubFormula` | `\<f` | Custom (`settings.json`) |
| `≺ᴰ` | `SubDerivation` | `\<D` | Custom (`settings.json`) |
| `≺ᶜᵘᵗ` | Lexicographic cut order (`Prod.Lex`) | `\<cut` | Custom (`settings.json`) |
| `𝒜`, `ℬ`, `𝒞` | `MFormula` variables | `\McA`, `\McB`, `\McC` | Built-in (`vscode-lean4`) |
| `𝒟`, `ℰ` | Derivation variables | `\McD`, `\McE` | Built-in (`vscode-lean4`) |
| `𝒪`, `σ` | Operator / structural maps | `\McO`, `\sigma` | Built-in (`vscode-lean4`) |
| `⇒` | `Derivation` sequent arrow | `\=>` | Built-in (`vscode-lean4`) |
| `⊸`, `⊗`, `⊕`, `⊤` | Linear/Adjoint connectives | `\multimap`, `\ox`, `\o+`, `\top` | Built-in (`vscode-lean4`) |
| `↑`, `↓` | Adjoint shifts (`Up`, `Down`) | `\u`, `\d` | Built-in (`vscode-lean4`) |
