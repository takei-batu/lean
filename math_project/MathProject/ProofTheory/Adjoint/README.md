# Adjoint Logic (`ADJE`) — Lean 4 Formalization

Constructive (`Type`-valued, `#eval`-computable, `Classical.choice`-free, `sorry`-free) formalization of **`Multiset`-based ADJE** with mode-dependent operators (`𝒪`), structural rules (`σ`), Admissibility of Multicut (Theorem 3.1.1), and Cut Elimination (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).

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
    Multicut["Multicut.lean"]
    Theorem["ADJE_theorem.lean"]
  end

  subgraph Aux["Models, Examples & Benchmarks"]
    LNL["LNL.lean"]
    Example["ADJE_example.lean"]
    Bench["Benchmark/"]
  end

  Mode --> Formula
  Formula --> Split
  Formula --> ADJE
  Split --> Basic
  ADJE --> Basic
  Basic --> Multicut
  Multicut --> Theorem
  Mode -.-> LNL
  LNL -.-> Example
  Theorem -.-> Example
  Basic -.-> Bench
```

| File | Role | Key Exports | Status |
|---|---|---|---|
| [Mode.lean](Mode.lean) | Abstract mode structure | `StLabel` (`𝖶`, `𝖢`), `HasSigma` (`σ`), `OpSet`/`HasOperator` (`𝒪`), `Allow` | Done |
| [LNL.lean](LNL.lean) | Concrete LNL mode model | `LNLMode` (`L ≤ U`), `HasSigma`/`HasOperator`/`ToString` instances | Done |
| [Formula.lean](Formula.lean) | Mode-indexed formulas & subformula order | `Formula`, `MFormula`, `decEq`, `DoI` (`≥ₘ`), `ToString`, `SubFormula` (`≺ᶠ`) | Done |
| [Split.lean](Split.lean) | Constructive `Multiset.replicate` splitting | `replicate_eq_cons_of_ne`, `ReplicateSplit`, `splitReplicate`, `coe_diff_replicate` | Done |
| [ADJE.lean](ADJE.lean) | Sequent calculi, list extraction, structural WF | `Derivation` (`⇒`), `Derivation'` (`⇒ᶜᵘᵗ`), `⊢`, `⊢ᶜᵘᵗ`, `getList`/`getList_eq`, `Weakening'`/`Contraction'`, `Weakening_ctx`/`Contraction_ctx`, `SubDerivation` (`≺ᴰ`) | Done |
| [ADJE_example.lean](ADJE_example.lean) | Examples & computability checks | `LNLMode` derivations, cut examples + `#eval` tests (`getList`, `cut_free`) | Done |
| [Basic_Multicut.lean](Basic_Multicut.lean) | Data structures & spec for `Multicut` | `μ`, `Contraction_n`, `RuleKind`, `leftPrincipal`, `actsOnCut`, `≺ᶜᵘᵗ`, `CutIH`, `cut_dec` | Done |
| [Multicut.lean](Multicut.lean) | Admissibility of Multicut (Theorem 3.1.1) | `Multicut` + 11 case lemmas (all `cases`/`case`, 552 lines) | **Done** |
| [ADJE_theorem.lean](ADJE_theorem.lean) | Cut Elimination theorem | `Cut`, `cut_with`, `cut_free`, `Cut_Elimination` (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`) | **Done** |
| [Benchmark/Benchmark_match_vs_case.lean](Benchmark/Benchmark_match_vs_case.lean) | Isolated `cases` vs `match` benchmark | 6 strategies (single / sequential / parallel, `#bench` / `#skip`) | Reference |
| [Benchmark/Benchmark_Multicut_v1.lean](Benchmark/Benchmark_Multicut_v1.lean) | Full `Multicut` (`match` on 8 lemmas) | Per-declaration `#bench` baseline | Reference |
| [Benchmark/Benchmark_Multicut_v2.lean](Benchmark/Benchmark_Multicut_v2.lean) | Full `Multicut` (`cases`/`case` throughout) | Per-declaration `#bench` comparison | Reference |

*Archived prototypes (not imported): `wip/`, `wip2/`, `List+Perm/`.*

### `Multicut.lean` Structure (All Cases Proved, 0 `sorry`)

- **`n = 0`**: `Weakening_ctx` (directly in `Multicut`)
- **Identity (`n + 1`)**: `𝒟_identity`, `ℰ_identity`
- **`𝒟` Commutative (`n + 1`)**: `𝒟_commutative_struct` (2), `𝒟_commutative_left` (9)
- **`ℰ` Commutative (`n + 1`)**: `ℰ_commutative_right` (9), `ℰ_commutative_struct` (2), `ℰ_commutative_left` (9)
- **Structural on `𝒜` (`n + 1`)**: `structural` (`Weakening` / `Contraction`)
- **Principal (`n + 1`)**: `principal` dispatches `n = 0` → `principal_one` (9 pairs, `[DecidableEq M]`-free, no `splitReplicate`) and `n + 1` → `principal_contraction` (9 pairs, `hC`/`h_mu'` hoisted once)

### Roadmap

- **Identity Expansion**: WIP
- **ADJI** (Implicit structural rules): TBD (未定)
- **ADJF** (Focused calculus): TBD (未定)

---

## 2. Key Design Decisions

1. **Choice-free `Multiset` derivations (`ADJE.lean`)**
   - `Multiset` is a quotient (`Quot`) so `Quot.out` would break computability and `Multiset.induction` only targets `Prop`.
   - Zero-premise rules `Zero_L` and `Top_R` carry an explicit `(Γ : List (MFormula M))` witness, allowing `Derivation.getList` to reconstruct a concrete `List` representative of `Γ` purely structurally (`getList_eq`).
   - Generalized structural rules `Weakening'` / `Contraction'` operate on `List` and are wrapped as `Weakening_ctx` / `Contraction_ctx` over `Multiset` using `𝒟.getList` + `getList_eq 𝒟`.
2. **Constructive context splitting with `Multiset.replicate` (`Split.lean`)**
   - *Why `Multiset.replicate n 𝒜 + Γ` over custom `cons_n`*: Once `hΔ : Δ = ...` was decoupled from `ℰ`'s index, propositional `replicate_succ` + `cons_add` became negligible, and switching to `Multiset.replicate` cut `Split.lean` from 131 → 85 lines by reusing Mathlib's `count_replicate`, `replicate_add`, `le_count_iff_replicate_le`, `sub_add_cancel`, `add_cons`, and `ac_rfl` (while `n = 1` remains definitionally `𝒜 ::ₘ Γ` via `rfl`).
   - `splitReplicate` splits `Φ₁ + Φ₂ = replicate n 𝒜 + Γ` computably via `Multiset.count`, and `coe_diff_replicate` recovers `Γ` as `Δ'.diff (List.replicate n 𝒜)` in 0-premise rules (`Zero_L` / `Top_R`) without a custom `erase_n`.
3. **Decoupled `hΔ`, structural termination & `cases`-only dispatch (`Basic_Multicut.lean` / `Multicut.lean`)**
   - `Multicut` and `CutIH` take `(hΔ : Δ = replicate n 𝒜 + Γ₂)` before `(𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)` instead of baking `replicate` into `ℰ`'s index, eliminating all `generalize` calls and `▸` casts.
   - Terminates on `(𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Δ, 𝒞, ℰ⟩)` under `≺ᶜᵘᵗ := Prod.Lex SubFormula (Prod.Lex SubDerivation SubDerivation)` — no `Derivation.size` / `Nat` measure; 1-step decreases are closed by the `cut_dec` tactic macro.
   - `principal` splits into `principal_one` (`n = 0`, `Δ = 𝒜 ::ₘ Γ₂`) and `principal_contraction` (`n + 2` copies); both case-split `ℰ` first and substitute `𝒜` from `h_cut`, so `cases 𝒟` prunes all mismatched right rules by dependent typing alone (no `OpKind` tag needed).
   - Every `Derivation` elimination in `Multicut.lean` uses `cases`/`case` rather than `match`, allowing shared preambles (`rw [cons_add]`, `replicate_eq_cons_of_ne`, `subst 𝒜`) to be hoisted via `all_goals` and cutting file-wide heartbeats in half.
4. **Constructive `Cut_Elimination` (`ADJE_theorem.lean`)**
   - `Cut_Elimination` keeps `[DecidableEq M]` (matching `cut_free` / `Multicut`) with `set_option linter.unusedDecidableInType false in` so the entire development stays free of `Classical.choice`.

---

## 3. Pattern-Matching Benchmarks (`Benchmark/`)

Dependent `match` on the 21-constructor `Derivation` inductive generates large auxiliary matchers (`foo.match_k`) + splitters and runs generic `contradictionCore` on unreachable branches. Using `cases`/`case` applies `Derivation.casesOn` directly and prunes impossible branches via `ruleKind`, remaining identically computable while dramatically reducing heartbeats and elaboration time.

### 3a. Isolated `cases` vs `match` ([Benchmark_match_vs_case.lean](Benchmark/Benchmark_match_vs_case.lean))

Pure 21-constructor splitting into `Unit` (all branches `exact ()`; `OpKind` is kept `private` inside the benchmark only for `match_par` where simultaneous matching cannot `subst 𝒜` between `𝒟` and `ℰ`):

| # | Strategy | Heartbeats | Wall Time | vs `cases` (hb) |
|---|---|---:|---:|---:|
| 1 | `cases_single` (`cases 𝒟`, 9 arms) | **2,005** | **157 ms** | 1.0× |
| 2 | `match_single` (`match 𝒟`, 9 arms) | 23,557 | 1,070 ms | **11.7×** |
| 3 | `cases_seq` (`cases 𝒟 with` → `cases ℰ with`) | 15,553 | 1,316 ms | 1.04× |
| 4 | `cases_par` (`cases 𝒟; all_goals cases ℰ`) | **14,923** | **1,236 ms** | **1.0×** |
| 5 | `match_seq` (`match 𝒟 with` → `match ℰ with`) | 166,713 | 8,423 ms | **11.2×** |
| 6 | `match_par` (`match 𝒟, ℰ with`, 21×21 matrix) | 686,934 | 29,018 ms | **46.0×** |

Key takeaway: `match` costs **11×–12×** more heartbeats than `cases` for both 1-stage and 2-stage sequential splits, and **46×** for parallel 2-derivation splits — 2-stage `cases_par` (14,923 hb) is lighter than even 1-stage `match_single` (23,557 hb).

### 3b. Full `Multicut` Proof: `match` vs `cases` ([v1](Benchmark/Benchmark_Multicut_v1.lean) vs [v2](Benchmark/Benchmark_Multicut_v2.lean))

Converting the 8 `match`-based lemmas in the complete `Multicut` proof to `cases`/`case` (+ hoisting preambles with `all_goals`):

| Lemma | `v1` (`match`) | `v2` (`cases`) | Speedup (hb) |
|---|---:|---:|---:|
| `𝒟_identity` | 11,325 hb / 620 ms | 2,251 hb / 254 ms | 5.0× |
| `ℰ_identity` | 13,621 hb / 631 ms | 1,929 hb / 146 ms | 7.1× |
| `𝒟_commutative_struct` | 24,116 hb / 1,135 ms | 4,237 hb / 265 ms | 5.7× |
| `𝒟_commutative_left` | 50,788 hb / 2,297 ms | 10,187 hb / 607 ms | 5.0× |
| `ℰ_commutative_right` | 28,457 hb / 1,182 ms | 9,576 hb / 553 ms | 3.0× |
| `ℰ_commutative_struct` | 26,476 hb / 1,230 ms | 3,575 hb / 216 ms | 7.4× |
| `ℰ_commutative_left` | 62,043 hb / 2,743 ms | 13,836 hb / 767 ms | 4.5× |
| `structural` | 27,087 hb / 1,264 ms | 4,141 hb / 252 ms | 6.5× |
| **8 Converted Lemmas Subtotal** | **243,913 hb / 11.1 s** | **49,732 hb / 3.1 s** | **4.9× (−80%)** |
| `principal_one` + `principal_contraction` + `principal` + `Multicut` *(unchanged)* | 128,089 hb / 7.3 s | 127,855 hb / 7.3 s | — |
| **Full File Total** | **372,002 hb / 18.4 s** | **177,587 hb / 10.4 s** | **2.1× (−52%)** |

Toggle individual benchmarks in `Benchmark/*.lean` by switching `#bench` ↔ `#skip`.

---

## 4. Lean 4 Pitfalls & Workarounds

<details>
<summary><strong>Click to expand</strong> (<code>Allow</code> / <code>Multiset</code> &amp; <code>Quot</code> / <code>Multicut</code> &amp; <code>cases</code>)</summary>

### `Allow` & Syntax
- **Early `Allow` synthesis (`outParam`)**: Pass `(m := L)` explicitly when explicit args appear before `m` is unified (`Tensor_R`, `Imp_L`, `Zero_L`, `Top_R`). When multiple `Allow` hypotheses are in scope, pass named instances (e.g., `.Zero (zero := zero)`).
- **`Allow` inside `match` patterns**: Bind as a named wildcard or variable: `| .Plus_L (plus := _) ... =>` (or `(plus := h)` when passing it to the RHS, as in `cut_with`/`cut_free`).
- **`Top` / `Zero` dot notation**: Collides with typeclasses `Top`/`Zero`; write `Formula.With .Top pL` / `Formula.Plus Zero pL`.
- **Overloaded `≥ₘ`**: Defined for both `List` (`DoI`) and `Multiset` (`MDoI`); annotate `{Γ₁ Γ₂ : Multiset (MFormula M)}` when ambiguous.
- **Section `variable`s in recursion**: Section `variable`s are fixed across recursive calls; declare varying indices (`{n}`, `{Γ}`, `{𝒞}`, etc.) directly on recursive `def`s (`Multicut`, `cut_with`, `cut_free`).

### `Multiset` & `Quot`
- **Propositional commutativity**: `{a, b}` parses as `insert a {b}`; use `rw [Multiset.pair_comm]` or `change (a ::ₘ b ::ₘ 0) ⇒ _` before `rw [Multiset.cons_swap]`. (`#eval` erases `Quot.sound` casts cleanly; kernel `rfl` can get stuck on them.)
- **No `contradiction` on `0 = a ::ₘ s`**: `Multiset` is a `Quot`, not an `inductive` type, so `0` and `::ₘ` are not distinct constructors; close `0 = replicate (n + 1) 𝒜 + Γ₂` with `simp only [replicate_succ, cons_add, zero_ne_cons] at hΔ`.
- **Dependent elimination on `SubDerivation`**: Direct `cases h` on `h : y ≺ᴰ ⟨Γ, 𝒞, 𝒟⟩` fails due to `Quot` unification; factor via `subDerivation_mem_premises : x ≺ᴰ y → x ∈ y.premises`.
- **Matching on `ℰ` over `Multiset.replicate`**: Decoupling `(hΔ : Δ = replicate n 𝒜 + Γ₂)` from `(ℰ : Δ ⇒ 𝒞)` avoids `Quot` dependent-elimination failures, `generalize`, and `▸` casts.

### `Multicut`, `CutIH` & `cases`
- **`dsimp only` after `subst 𝒜` in `principal`**: Run `dsimp only at h_doi h_mk ...` so `⟨m, A.Imp B⟩.1` reduces to `m`; otherwise calling `ih` with `h_mk` eagerly unifies `?φ` with `⟨m, A.Imp B⟩` instead of subformulas `A`/`B`.
- **`case` binder alignment & `subst Γ₂`**: `case tag x₁ ... xₖ` renames the last `k` inaccessible variables. When hoisting `subst` into `all_goals` before `case` (as in `principal_one`), use `subst Γ₂` rather than `subst hΔ` so `Δ'` (`Γ✝`) is preserved and `case` binder positions stay aligned.
- **`grind` on `MDoI` (`≥ₘ`)**: `h_doi : ⟨l, α.Plus β⟩ ::ₘ Γ₁' ≥ₘ 𝒜.1` is universally quantified over elements, so `grind` needs `have : l ≥ 𝒜.1 := h_doi _ (mem_cons_self ..)` when the goal only mentions `l` or a different formula `⟨l, α⟩`.
- **Inferring `n'` in `CutIH` / `iff_two`**: Pass `have h_mu' : n + 1 ∈ μ m := ...` upfront and specify `(n := n + 2)` in `iff_two (n := n + 2) (by omega) m`.

</details>

---

## 5. Conventions & VS Code Unicode Input

**Naming**: `A, B : Formula m` (`principal`) · `α, β : Formula l` (commutative) · `𝒜, ℬ, 𝒞, φ : MFormula M` · `𝒟, ℰ : Derivation` · `Γ, Δ, Φ : Multiset (MFormula M)`.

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
