# Adjoint Logic (`ADJE`) — Lean 4 Formalization

Constructive (`Type`-valued, `#eval`-computable, `Classical.choice`-free) formalization of **`Multiset`-based ADJE** with mode-dependent operators (`𝒪`), structural rules (`σ`), Admissibility of Multicut (Theorem 3.1.1), and Cut Elimination (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).

---

## 1. Architecture & Progress

```mermaid
flowchart LR
  subgraph Core["Core"]
    Mode["Mode.lean"]
    Formula["Formula.lean"]
    Split["Split.lean"]
    ADJE["ADJE.lean"]
  end

  subgraph Metatheory["Metatheory"]
    Basic["Basic_Multicut.lean"]
    Multicut["Multicut.lean (WIP: 4/10)"]
    Theorem["ADJE_theorem.lean"]
  end

  subgraph Aux["Examples & Benchmarks"]
    Example["ADJE_example.lean"]
    Bench["Benchmark_Multicut.lean"]
  end

  Mode --> Formula
  Formula --> Split
  Formula --> ADJE
  Split --> Basic
  ADJE --> Basic
  Basic --> Multicut
  Multicut --> Theorem
  ADJE -.-> Example
  Basic -.-> Bench
```

| File | Role | Key Exports | Status |
|---|---|---|---|
| [Mode.lean](Mode.lean) | Mode structure & concrete model | `StLabel` (`𝖶`, `𝖢`), `HasSigma` (`σ`), `OpSet`/`HasOperator` (`𝒪`), `Allow`, `LNLMode` (`L ≤ U`) | Done |
| [Formula.lean](Formula.lean) | Mode-indexed formulas & subformula order | `Formula`, `MFormula`, `decEq`, `DoI` (`≥ₘ`), `ToString`, `SubFormula` (`≺ᶠ`) | Done |
| [Split.lean](Split.lean) | Constructive `Multiset` multiplicity & splitting | `cons_n`, `cons_n_eq_cons_of_ne`, `ConsNSplit`, `splitConsN` | Done |
| [ADJE.lean](ADJE.lean) | Sequent calculi, list extraction, structural WF | `Derivation` (`⇒`), `Derivation'` (`⇒ᶜᵘᵗ`), `⊢`, `⊢ᶜᵘᵗ`, `getList`/`getList_eq`, `Weakening'`/`Contraction'`, `SubDerivation` (`≺ᴰ`) | Done |
| [ADJE_example.lean](ADJE_example.lean) | Examples & computability checks | `LNLMode` derivations + `#eval` tests (`getList`) | Done |
| [Basic_Multicut.lean](Basic_Multicut.lean) | Data structures & spec for `Multicut` | `μ`, `Contraction_n`, `RuleKind`, `leftPrincipal`, `actsOnCut`, `≺ᶜᵘᵗ`, `CutIH`, `cut_dec` | Done |
| [Multicut.lean](Multicut.lean) | Admissibility of Multicut (algorithm) | `Multicut` (verified termination) + 10 case lemmas | 4/10 proved |
| [ADJE_theorem.lean](ADJE_theorem.lean) | Cut Elimination theorem | `Cut`, `cut_with`, `cut_free`, `Cut_Elimination` (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`) | Done* |
| [Benchmark_Multicut.lean](Benchmark_Multicut.lean) | Matcher heartbeat/time benchmarks | `#bench` / `#skip` harness comparing 6 dispatch strategies | Reference |

*\* `ADJE_theorem.lean` itself is `sorry`-free and relies on `Multicut`.*
*Archived prototypes (not imported): `wip/`, `wip2/`, `List+Perm/`.*

### `Multicut.lean` Case Checklist

- **Proved (`sorry`-free)**: `weakening` (`n = 0`), `𝒟_identity`, `ℰ_identity`, `structural`, top-level `Multicut` dispatcher
- **Remaining (`sorry` skeletons ready)**:
  - `𝒟` commutative: `𝒟_commutative_struct` (2), `𝒟_commutative_left` (9)
  - `ℰ` commutative: `ℰ_commutative_right` (9), `ℰ_commutative_struct` (2), `ℰ_commutative_left` (9)
  - `principal`: 9 matching `(left, right)` pairs (`cases ℰ` → `subst 𝒜` → `cases 𝒟`, no `OpKind` / `maxHeartbeats` bump)

---

## 2. Key Design Decisions

1. **Choice-free `Multiset` derivations (`ADJE.lean`)**
   - `Multiset` is a quotient (`Quot`) so `Quot.out` would break computability and `Multiset.induction` only targets `Prop`.
   - Zero-premise rules `Zero_L` and `Top_R` carry an explicit `(Γ : List (MFormula M))` witness, allowing `Derivation.getList` to reconstruct a concrete `List` representative of `Γ` purely structurally (`getList_eq`).
   - Generalized structural rules `Weakening'` / `Contraction'` take `List` and are invoked inside `Multicut` via `𝒟.getList` + `getList_eq 𝒟`.
2. **Constructive context splitting (`Split.lean`)**
   - Splitting `Φ₁ + Φ₂ = cons_n n 𝒜 Γ` in `Tensor_R` / `Imp_L` is computed directly via `Multiset.count` (`i := min n (Φ₁.count 𝒜)`, `j := n - i`, `Γ₁' := Φ₁ - cons_n i 𝒜 0`, `Γ₂' := Φ₂ - cons_n j 𝒜 0`) in `splitConsN`. Internal helper lemmas are `private` to keep downstream `simp` sets small.
3. **Decoupled `hΔ`, pure structural termination & module split (`Basic_Multicut.lean` / `Multicut.lean`)**
   - `Multicut` and `CutIH` take `(ℰ : Δ ⇒ 𝒞)` and `(hΔ : Δ = cons_n n 𝒜 Γ₂)` instead of baking `cons_n` into `ℰ`'s index. This removes all `generalize` calls and `▸` casts when passing premises like `⟨m, B⟩ ::ₘ cons_n ... ⇒ 𝒞` to `ih` (simply pass `cons_n_cons` / `cons_n_cons₂`).
   - Terminates on `(𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Δ, 𝒞, ℰ⟩)` under `≺ᶜᵘᵗ := Prod.Lex SubFormula (Prod.Lex SubDerivation SubDerivation)` — no `Derivation.size` / `Nat` measure; 1-step decreases are discharged by the `cut_dec` tactic macro.
   - `principal` case-splits `ℰ` first and substitutes `𝒜` from `h_cut`, so `cases 𝒟` prunes all mismatched right rules by dependent typing alone (no `OpKind` tag needed).
4. **Constructive `Cut_Elimination` (`ADJE_theorem.lean`)**
   - `Cut_Elimination` keeps `[DecidableEq M]` (matching `cut_free` / `Multicut`) with `set_option linter.unusedDecidableInType false in` so the entire development stays free of `Classical.choice`.

---

## 3. Pattern-Matching Benchmarks (`Benchmark_Multicut.lean`)

Dependent `match` on 21-constructor inductives generates large auxiliary matchers (`foo.match_k`) carrying `ih : CutIH` and runs generic `contradictionCore` on pruned branches. Using `cases` reduces heartbeat usage by **11×–54×** while remaining identically computable (`Derivation.casesOn`). (`Multicut.lean` uses `cases ℰ` → `subst 𝒜` → `cases 𝒟` without needing `OpKind`; `OpKind` is kept `private` inside `Benchmark_Multicut.lean` for reference.)

| # | Strategy | Heartbeats | Wall Time | Notes |
|---|---|---:|---:|---|
| 1 | `principal_cases_nested` | 23,772 | 1,659 ms | 2-stage `cases 𝒟` → `cases ℰ` |
| 2 | `principal_cases_flat` | **25,273** | **1,793 ms** | Flat `cases`, no `maxHeartbeats` bump |
| 3 | `principal_split` | 50,462 | 2,008 ms | Per-connective helpers + 1-stage `match 𝒟` |
| 4 | `multicut_direct` | 141,726 | 5,290 ms | Direct exhaustive `match 𝒟, ℰ` (42 arms, `G3ip`-style) |
| 5 | `principal_two_stage` | 267,135 | 12,310 ms | 2-stage `match 𝒟` → `match ℰ` (exceeds default 200k limit) |
| 6 | `principal_parallel` | ~1,333,699 | — | Parallel `match 𝒟, ℰ` (21×21 matcher before pruning) |

Toggle individual benchmarks in [Benchmark_Multicut.lean](Benchmark_Multicut.lean) by switching `#bench` ↔ `#skip`.

---

## 4. Lean 4 Pitfalls & Workarounds

<details>
<summary><strong>Click to expand</strong> (<code>Allow</code> / <code>Multiset</code> &amp; <code>Quot</code> / <code>Multicut</code> &amp; <code>CutIH</code>)</summary>

### `Allow` & Syntax
- **Early `Allow` synthesis (`outParam`)**: Pass `(m := L)` explicitly when explicit args appear before `m` is unified (`Tensor_R`, `Imp_L`, `Zero_L`, `Top_R`). When multiple `Allow` hypotheses are in scope, pass named instances (e.g., `.Zero (zero := zero)`).
- **`Allow` inside `match` patterns**: Bind as a named wildcard or variable: `| .Plus_L (plus := _) ... =>` (or `(plus := h)` when passing it to the RHS, as in `cut_with`/`cut_free`).
- **`Top` / `Zero` dot notation**: Collides with typeclasses `Top`/`Zero`; write `Formula.With .Top pL` / `Formula.Plus Zero pL`.
- **Overloaded `≥ₘ`**: Defined for both `List` (`DoI`) and `Multiset` (`MDoI`); annotate `{Γ₁ Γ₂ : Multiset (MFormula M)}` when ambiguous.
- **Section `variable`s in recursion**: Section `variable`s are fixed across recursive calls; declare varying indices (`{n}`, `{Γ}`, `{𝒞}`, etc.) directly on recursive `def`s (`Multicut`, `cut_with`, `cut_free`).

### `Multiset` & `Quot`
- **Propositional commutativity**: `{a, b}` parses as `insert a {b}`; use `rw [Multiset.pair_comm]` or `change (a ::ₘ b ::ₘ 0) ⇒ _` before `rw [Multiset.cons_swap]`. (`#eval` erases `Quot.sound` casts cleanly; kernel `rfl` can get stuck on them.)
- **Dependent elimination on `SubDerivation`**: Direct `cases h` on `h : y ≺ᴰ ⟨Γ, 𝒞, 𝒟⟩` fails due to `Quot` unification; factor via `subDerivation_mem_premises : x ≺ᴰ y → x ∈ y.premises`.
- **Matching on `ℰ` over `cons_n`**: Direct `match ℰ` on `ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞` fails due to `Quot` dependent elimination; decoupling into `(ℰ : Δ ⇒ 𝒞)` and `(hΔ : Δ = cons_n n 𝒜 Γ₂)` avoids both `generalize` and `▸` casts.

### `Multicut` & `CutIH`
- **`subst` direction**: Given `h_cut : φ = 𝒜`, run `subst φ` (not `subst h_cut`) so `𝒜` is preserved instead of becoming `φ` or `𝒜✝`.
- **Inferring `n'` in `CutIH`**: Lean does not reverse-unify `cons_n ?n' 𝒜 Γ₂` against `𝒜 ::ₘ 𝒜 ::ₘ cons_n n 𝒜 Γ₂`; pass `have h_mu' : n + 2 ∈ μ 𝒜.1 := ...` upfront or specify `(n' := n + 2)`.

</details>

---

## 5. Conventions & VS Code Unicode Input

**Naming**: `A, B : Formula m` · `𝒜, ℬ, 𝒞, φ : MFormula M` · `𝒟, ℰ : Derivation` · `Γ, Δ, Φ : Multiset (MFormula M)`.

| Symbol | Meaning | Input (VS Code) | Source |
|---|---|---|---|
| `𝖶`, `𝖢` | `StLabel.W`, `StLabel.C` | `\weak`, `\cont` | Custom |
| `≥ₘ`, `::ₘ` | Mode independence, `Multiset.cons` | `\>=m`, `\::m` | Custom |
| `≺ᶠ`, `≺ᴰ`, `≺ᶜᵘᵗ` | `SubFormula`, `SubDerivation`, cut order | `\<f`, `\<D`, `\<cut` | Custom |
| `⇒`, `⇒ᶜᵘᵗ`, `⊢`, `⊢ᶜᵘᵗ` | Derivations & provability (cut-free / with cut) | `\=>`, `\|-` (+ `^cut`) | Built-in |
| `𝒜, ℬ, 𝒞` / `𝒟, ℰ` / `𝒪, σ` | Formulas / Derivations / Maps | `\McA`..`\McE`, `\McO`, `\sigma` | Built-in |
| `⊸, ⊗, ⊕, ⊤, ↑, ↓` | Linear/Adjoint connectives & shifts | `\multimap`, `\ox`, `\o+`, `\top`, `\u`, `\d` | Built-in |

<details>
<summary><strong><code>.vscode/settings.json</code> snippet</strong> (do not prefix keys with <code>\\</code>)</summary>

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

</details>
