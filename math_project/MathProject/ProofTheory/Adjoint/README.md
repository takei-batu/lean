# Adjoint Logic — Lean 4 Formalization

Constructive (`Type`-valued, `#eval`-computable, `noncomputable`-free, `Quot.out`-free, `sorry`-free) Lean 4 formalization of **Adjoint Logic** over `Multiset` contexts with mode-dependent operators (`𝒪`) and structural rules (`σ`).

Currently complete for **`ADJE`** (explicit structural rules): Declaration of Independence preservation (`DoI_Preservation`), Admissibility of Multicut (Theorem 3.1.1) and single cut (`Cut_Admissible`), Cut Elimination (`Γ ⊢ᴱ 𝒞 ↔ Γ ⊢ᴱᶜᵘᵗ 𝒞`), Shift Adjunction (`adjunction`), Identity Expansion (Theorem 3), and the Subformula Property — with **`ADJI`**, **`ADJF`**, and **logic embeddings** on the roadmap.

> **For Japanese readers:** A brief introduction to Adjoint Logic (in Japanese, PDF) is available [here](https://www2.kobe-u.ac.jp/~tk/jp/workshop/proof_theory_2026/proof_theory_2026_Ikadai.pdf).

---

## Table of Contents

- [1. Architecture and Dependencies](#1-architecture-and-dependencies)
  - [Module Dependency Graph](#module-dependency-graph)
  - [File Overview](#file-overview)
  - [Multicut Structure](#multicut-structure)
- [2. Roadmap](#2-roadmap)
- [3. Key Design Decisions](#3-key-design-decisions)
- [4. Constructivity and Axiom Audit](#4-constructivity-and-axiom-audit)
- [5. Pattern-Matching Benchmarks](#5-pattern-matching-benchmarks)
  - [5a. Isolated Cases vs Match](#5a-isolated-cases-vs-match)
  - [5b. Full Multicut Proof](#5b-full-multicut-proof)
- [6. Lean 4 Pitfalls and Workarounds](#6-lean-4-pitfalls-and-workarounds)
- [7. Conventions and VS Code Unicode Input](#7-conventions-and-vs-code-unicode-input)
- [8. References](#8-references)

---

## 1. Architecture and Dependencies

### Module Dependency Graph

Solid arrows (`-->`) denote current actual `import`s; dashed arrows (`-.->`) denote planned dependencies.

```mermaid
flowchart TD
  subgraph Core["Layer 0: Core (Shared)"]
    Mode["Mode.lean"]
    Formula["Formula.lean"]
    DoI["DoI.lean"]
    Split["Split.lean"]
  end

  subgraph ADJE_dir["Layer 1: ADJE/ (Explicit Structural Rules)"]
    ADJE_Basic["ADJE/Basic.lean"]
    ADJE_DoI["ADJE/DoI.lean"]
    ADJE_IdExp["ADJE/IdExp.lean"]
    ADJE_SFP["ADJE/SFP.lean"]
    ADJE_MDefs["ADJE/MulticutDefs.lean"]
    ADJE_MC["ADJE/Multicut.lean"]
    ADJE_Cut["ADJE/CutElim.lean"]
    ADJE_Adj["ADJE/Adjunction.lean"]
    ADJE_Thm["ADJE/Theorems.lean"]
  end

  subgraph ADJI_dir["Layer 1: ADJI/ (Implicit)"]
    ADJI["ADJI/ADJI.lean (WIP)"]
  end

  subgraph ADJF_dir["Layer 1: ADJF/ (Focused)"]
    ADJF["ADJF/ (Planned)"]
  end

  subgraph Equiv_dir["Layer 2: Cross-Calculus Bridges (Planned)"]
    Equiv_EI["ADJE ↔ ADJI"]
    Focal["Focalization"]
  end

  subgraph Emb_dir["Layer 3: Embeddings/, Benchmark/ & Experiments/"]
    ILL["Embeddings/ILL.lean"]
    ILL_Ex["Embeddings/ILL_example.lean"]
    Bench["Benchmark/"]
    Exp["Experiments/"]
  end

  Mode --> Formula
  Formula --> DoI
  Formula --> Split

  DoI --> ADJE_Basic
  ADJE_Basic --> ADJE_DoI
  ADJE_Basic --> ADJE_IdExp
  ADJE_Basic --> ADJE_SFP
  ADJE_Basic --> ADJE_MDefs
  Split --> ADJE_MDefs
  ADJE_MDefs --> ADJE_MC
  ADJE_MC --> ADJE_Cut
  ADJE_MC --> ADJE_Adj
  ADJE_DoI --> ADJE_Thm
  ADJE_IdExp --> ADJE_Thm
  ADJE_SFP --> ADJE_Thm
  ADJE_Cut --> ADJE_Thm
  ADJE_Adj -.-> ADJE_Thm

  DoI -.-> ADJI
  DoI -.-> ADJF

  ADJE_Basic -.-> Equiv_EI
  ADJI -.-> Equiv_EI
  ADJI -.-> Focal
  ADJF -.-> Focal

  Mode --> ILL
  ILL --> ILL_Ex
  ADJE_Thm --> ILL_Ex
  ADJE_Thm --> Bench
  ADJE_Basic -.-> Exp
```

**Dependency rules:**
- **Layer 0 (`Core`)**: `Mode.lean` (pure mode algebra), `Formula.lean` (`Multiset`-free formulas & `SubFormula`), `DoI.lean` (`Multiset`-based `DoI` / `≥ₘ`), and `Split.lean` (`Multiset.replicate` splitting) are shared across all calculi and models.
- **Layer 1 (`ADJE/`, `ADJI/`, `ADJF/`)**: Calculi are strictly independent and **never import each other**. Internal metatheorems are split into independent leaf modules (`DoI`, `CutElim`, `Adjunction`, `IdExp`, `SFP`, aggregated by `Theorems.lean`) above `Basic` / `Multicut`.
- **Layer 2 (Cross-calculus bridges)**: Soundness & Completeness between calculi (`ADJE ↔ ADJI`, Focalization) live above Layer 1 so the dependency graph stays strictly acyclic.
- **Layer 3 (`Embeddings/`, `Benchmark/`, `Experiments/`)**: Concrete mode models (`Embeddings/ILL.lean`, etc.) depend only on `Mode.lean`; examples, benchmarks, and alternative algorithm experiments import whichever calculus layer they target.

### File Overview

<details open>
<summary><strong>Layer 0: Core</strong> — <code>Mode.lean</code>, <code>Formula.lean</code>, <code>DoI.lean</code>, <code>Split.lean</code> (4 files · Done)</summary>

| File | Role | Key Exports | Status |
|---|---|---|---|
| [Mode.lean](Mode.lean) | Abstract mode structure | `StLabel` (`𝖶`, `𝖢`), `HasSigma` (`σ`), `OpSet`/`HasOperator` (`𝒪`), `Allow`, `derive_allow` | Done |
| [Formula.lean](Formula.lean) | Mode-indexed formulas & subformula order (`Multiset`-free) | `Formula`, `MFormula` (`mode`/`formula`), `decEq`, `ToString`, `SubFormula` (`≺ᶠ`, `≼ᶠ`), `Formula.isAtomic` | Done |
| [DoI.lean](DoI.lean) | `Multiset` Declaration of Independence API | `DoI` (`≥ₘ`), 14 lemmas (`zero`, `of_singleton`, `singleton`, `singleton_iff`, `head`, `of_cons`, `cons`, `cons_iff`, `of_add_left`, `of_add_right`, `add`, `add_iff`, `refl`, `trans`) | Done |
| [Split.lean](Split.lean) | Constructive `Multiset.replicate` splitting | `replicate_eq_cons_of_ne`, `ReplicateSplit`, `splitReplicate`, `coe_diff_replicate` | Done |

</details>

<details open>
<summary><strong>Layer 1: <code>ADJE/</code></strong> — Explicit structural rules (9 files · Done)</summary>

| File | Role | Key Exports | Status |
|---|---|---|---|
| [ADJE/Basic.lean](ADJE/Basic.lean) | Sequent calculi (`namespace ADJE`), list extraction, structural WF | `Derivation` (`⇒ᴱ`/`⇒`), `Derivation'` (`⇒ᴱᶜᵘᵗ`/`⇒ᶜᵘᵗ`), `MDerivation` (`antecedent`/`succedent`/`deriv`), `Provable` (`⊢ᴱ`/`⊢`), `Provable'` (`⊢ᴱᶜᵘᵗ`/`⊢ᶜᵘᵗ`), `getList`/`getList_eq`, `Weakening'`/`Contraction'`, `Weakening_antecedent`/`Contraction_antecedent`, `isAtomic_Id`, `SubDerivation` (`≺ᴰᴱ`/`≺ᴰ`, `≼ᴰᴱ`/`≼ᴰ`, `acc`/`wf`) | Done |
| [ADJE/MulticutDefs.lean](ADJE/MulticutDefs.lean) | Data structures & spec for `Multicut` | `μ`, `Contraction_n`, `RuleKind`, `leftPrincipal`, `actsOnCut`, `≺ᴱᶜᵘᵗ`/`≺ᶜᵘᵗ`, `CutIH`, `cut_dec` | Done |
| [ADJE/Multicut.lean](ADJE/Multicut.lean) | Admissibility of Multicut (Theorem 3.1.1) & single cut | `Multicut` + 11 case lemmas, `Cut`, `Cut_Admissible` | **Done** |
| [ADJE/DoI.lean](ADJE/DoI.lean) | Bottom-up DoI preservation | `subDerivation_doi`, `DoI_Preservation` | **Done** |
| [ADJE/CutElim.lean](ADJE/CutElim.lean) | Cut Elimination (`⇒` ↔ `⇒ᶜᵘᵗ`) | `cut_with`, `cut_free`, `Cut_Elimination` | **Done** |
| [ADJE/Adjunction.lean](ADJE/Adjunction.lean) | Shift adjunction (`↓ ⊣ ↑`) | `id_down`, `id_up`, `adjunction_mp`, `adjunction_mpr`, `adjunction` | **Done** |
| [ADJE/IdExp.lean](ADJE/IdExp.lean) | Identity Expansion (Theorem 3) | `atomic_id`, `expand_id`, `Identity_Expansion` | **Done** |
| [ADJE/SFP.lean](ADJE/SFP.lean) | Subformula Property | `subDerivation_subFormula`, `Subformula_Property` | **Done** |
| [ADJE/Theorems.lean](ADJE/Theorems.lean) | Re-export barrel for ADJE metatheorems | Re-exports `ADJE.{DoI, CutElim, IdExp, SFP}` (incl. `Multicut`/`Cut`/`Cut_Admissible`) | **Done** |

</details>

<details>
<summary><strong>Layer 1: <code>ADJI/</code> &amp; <code>ADJF/</code></strong> — Implicit &amp; focused calculi (WIP / Planned)</summary>

| File | Role | Key Exports | Status |
|---|---|---|---|
| [ADJI/ADJI.lean](ADJI/ADJI.lean) | Implicit structural calculus (`ADJI`) | — | WIP |
| `ADJF/` | Focused calculus (`ADJF`) | — | Planned |

</details>

<details>
<summary><strong>Layer 3: <code>Embeddings/</code></strong> — Concrete mode models &amp; examples (2 files · Done)</summary>

| File | Role | Key Exports | Status |
|---|---|---|---|
| [Embeddings/ILL.lean](Embeddings/ILL.lean) | Concrete ILL mode model (`!A := ↓↑A`) | `ILLMode` (`L ≤ U`), `HasSigma`/`HasOperator`/`ToString` instances | Done |
| [Embeddings/ILL_example.lean](Embeddings/ILL_example.lean) | ILL examples, `!` properties & computability checks | `ILLMode` derivations, cut examples, `#eval` tests (`getList`, `cut_free`), `bang` (`!`) rules & Seely iso | Done |

</details>

<details>
<summary><strong>Layer 3: <code>Benchmark/</code></strong> — Performance benchmarks &amp; axiom audit (5 files · Reference)</summary>

| File | Role | Key Exports | Status |
|---|---|---|---|
| [Benchmark/Util.lean](Benchmark/Util.lean) | Shared benchmark command elaborators | `#bench`, `#skip` | Done |
| [Benchmark/MatchVsCase.lean](Benchmark/MatchVsCase.lean) | Isolated `cases` vs `match` benchmark | 6 strategies (single / sequential / parallel, `#bench` / `#skip`) | Reference |
| [Benchmark/Multicut/Match.lean](Benchmark/Multicut/Match.lean) | Full `Multicut` (`match` on 8 lemmas) | Per-declaration `#bench` baseline | Reference |
| [Benchmark/Multicut/Cases.lean](Benchmark/Multicut/Cases.lean) | Full `Multicut` (`cases`/`case` throughout) | Per-declaration `#bench` comparison | Reference |
| [Benchmark/CheckAxioms.lean](Benchmark/CheckAxioms.lean) | Reproducible `Classical.choice` dependency trace | `auditAxiomBoundary` via `Lean.collectAxioms` | Reference |

</details>

<details>
<summary><strong>Layer 3: <code>Experiments/</code></strong> — Alternative cut algorithms &amp; archived prototypes</summary>

| File / Folder | Role | Key Exports | Status |
|---|---|---|---|
| [Experiments/NatMeasure.lean](Experiments/NatMeasure.lean) | `Nat`-measure (`size`) `Multicut` variant | — | Planned |
| [Experiments/TotalOrder.lean](Experiments/TotalOrder.lean) | Independent total-order `Multiset.sort` variant | — | Planned |
| `Experiments/ListPerm/` | Archived `List` + `Perm` prototype (not imported) | — | Archived |
| `Experiments/wip/`, `Experiments/wip2/` | Early development prototypes (not imported) | — | Archived |

</details>

### Multicut Structure

All cases in [ADJE/Multicut.lean](ADJE/Multicut.lean) are proved with zero `sorry`s:

- **`n = 0`**: `Weakening_antecedent` (directly in `Multicut`)
- **Identity (`n + 1`)**: `𝒟_identity`, `ℰ_identity`
- **`𝒟` Commutative (`n + 1`)**: `𝒟_commutative_struct` (2), `𝒟_commutative_left` (9)
- **`ℰ` Commutative (`n + 1`)**: `ℰ_commutative_right` (9), `ℰ_commutative_struct` (2), `ℰ_commutative_left` (9)
- **Structural on `𝒜` (`n + 1`)**: `structural` (`Weakening` / `Contraction`)
- **Principal (`n + 1`)**: `principal` dispatches `n = 0` → `principal_one` (9 pairs, `[DecidableEq M]`-free, no `splitReplicate`) and `n + 1` → `principal_contraction` (9 pairs, `hC`/`h_mu'` hoisted once)

---

## 2. Roadmap

### Core & `ADJE/`
- [x] Mode algebra (`Mode.lean`), `Multiset`-free formulas (`Formula.lean`), `Multiset` DoI API (`DoI.lean`), constructive `Multiset.replicate` splitting (`Split.lean`)
- [x] `ADJE` sequent calculi (cut-free & with cut), `getList`, generalized `Weakening_antecedent` / `Contraction_antecedent`, `SubDerivation` WF ([ADJE/Basic.lean](ADJE/Basic.lean))
- [x] Admissibility of Multicut & single cut — Theorem 3.1.1, `Cut`, `Cut_Admissible` ([ADJE/Multicut.lean](ADJE/Multicut.lean))
- [x] Main metatheorems split into parallel leaf modules: `DoI_Preservation` ([ADJE/DoI.lean](ADJE/DoI.lean)), `Cut_Elimination` ([ADJE/CutElim.lean](ADJE/CutElim.lean)), `adjunction` ([ADJE/Adjunction.lean](ADJE/Adjunction.lean)), `Identity_Expansion` ([ADJE/IdExp.lean](ADJE/IdExp.lean)), `Subformula_Property` ([ADJE/SFP.lean](ADJE/SFP.lean)), aggregated in [ADJE/Theorems.lean](ADJE/Theorems.lean)
- [x] Namespace isolation (`namespace ADJE`) & dual notations (`⇒ᴱ`/`⇒`, `⊢ᴱ`/`⊢`, `≺ᴰᴱ`/`≺ᴰ`, `≺ᴱᶜᵘᵗ`/`≺ᶜᵘᵗ`)

### `ADJI/` (Implicit Structural Rules)
- [ ] `ADJI` sequent calculus definition (`namespace ADJI`, `⇒ᴵ`/`⇒`, `⊢ᴵ`/`⊢`)
- [ ] Admissibility of Weakening and Contraction in `ADJI`
- [ ] Soundness & Completeness between `ADJE` and `ADJI` (`Γ ⊢ᴱ 𝒞 ↔ Γ ⊢ᴵ 𝒞`)

### `ADJF/` (Focused Calculus — Stretch)
- [ ] `ADJF` focused sequent calculus definition (`namespace ADJF`, `⇒ꟳ`/`⇒`, `⊢ꟳ`/`⊢`)
- [ ] Focalization Soundness & Completeness

### `Embeddings/` (Models & Logic Embeddings — Stretch)
- [x] ILL mode structure ([Embeddings/ILL.lean](Embeddings/ILL.lean)) & `#eval` derivation / cut-elimination / `!` (`bang`) examples ([Embeddings/ILL_example.lean](Embeddings/ILL_example.lean))
- [ ] Formal Soundness & Completeness embeddings of concrete logics (e.g., LNL, intuitionistic / linear / S4 / substructural logics)

---

## 3. Key Design Decisions

1. **Choice-free `Multiset` derivations ([ADJE/Basic.lean](ADJE/Basic.lean))**
   - `Multiset` is a quotient (`Quot`) so `Quot.out` would break computability and `Multiset.induction` only targets `Prop`.
   - Zero-premise rules `Zero_L` and `Top_R` carry an explicit `(Γ : List (MFormula M))` witness, allowing `Derivation.getList` to reconstruct a concrete `List` representative of `Γ` purely structurally (`getList_eq`).
   - Generalized structural rules `Weakening'` / `Contraction'` operate on `List` and are wrapped as `Weakening_antecedent` / `Contraction_antecedent` over `Multiset` using `𝒟.getList` + `getList_eq 𝒟`.
2. **Constructive context splitting with `Multiset.replicate` ([Split.lean](Split.lean))**
   - *Why `Multiset.replicate n 𝒜 + Γ` over custom `cons_n`*: Once `hΔ : Δ = ...` was decoupled from `ℰ`'s index, propositional `replicate_succ` + `cons_add` became negligible, and switching to `Multiset.replicate` cut `Split.lean` from 131 → 85 lines by reusing Mathlib's `count_replicate`, `replicate_add`, `le_count_iff_replicate_le`, `sub_add_cancel`, `add_cons`, and `ac_rfl` (while `n = 1` remains definitionally `𝒜 ::ₘ Γ` via `rfl`).
   - `splitReplicate` splits `Φ₁ + Φ₂ = replicate n 𝒜 + Γ` computably via `Multiset.count`, and `coe_diff_replicate` recovers `Γ` as `Δ'.diff (List.replicate n 𝒜)` in 0-premise rules (`Zero_L` / `Top_R`) without a custom `erase_n`.
3. **Decoupled `hΔ`, structural termination & `cases`-only dispatch ([ADJE/MulticutDefs.lean](ADJE/MulticutDefs.lean) / [ADJE/Multicut.lean](ADJE/Multicut.lean))**
   - `Multicut` and `CutIH` take `(hΔ : Δ = replicate n 𝒜 + Γ₂)` before `(𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)` instead of baking `replicate` into `ℰ`'s index, eliminating all `generalize` calls and `▸` casts.
   - Terminates on `(𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Δ, 𝒞, ℰ⟩)` under `≺ᶜᵘᵗ := Prod.Lex Formula.SubFormula (Prod.Lex SubDerivation SubDerivation)` — no `Derivation.size` / `Nat` measure; 1-step decreases are closed by the `cut_dec` tactic macro.
   - `principal` splits into `principal_one` (`n = 0`, `Δ = 𝒜 ::ₘ Γ₂`) and `principal_contraction` (`n + 2` copies); both case-split `ℰ` first and substitute `𝒜` from `h_cut`, so `cases 𝒟` prunes all mismatched right rules by dependent typing alone (no `OpKind` tag needed).
   - Every `Derivation` elimination in `Multicut.lean` uses `cases`/`case` rather than `match`, allowing shared preambles (`rw [cons_add]`, `replicate_eq_cons_of_ne`, `subst 𝒜`) to be hoisted via `all_goals` and cutting file-wide heartbeats in half.
4. **Main metatheorems (`ADJE/{DoI,CutElim,Adjunction,IdExp,SFP}.lean` & [ADJE/Theorems.lean](ADJE/Theorems.lean)) & `theorem`/`lemma` convention**
   - `Provable` (`⊢`) / `Provable'` (`⊢ᶜᵘᵗ`) enforce the paper's presupposition (`Γ ≥ₘ 𝒞.mode ∧ Nonempty (Γ ⇒ 𝒞)`), and `DoI_Preservation` ([ADJE/DoI.lean](ADJE/DoI.lean)) proves bottom-up preservation across all subderivations (`≼ᴰ`), matching the paper's 3 bottom-up side conditions (`Imp_L`, `Down_R`, `Up_L`) without redundant top-down casts.
   - `Cut` and `Cut_Admissible` live in [ADJE/Multicut.lean](ADJE/Multicut.lean) so leaf theorem files ([ADJE/CutElim.lean](ADJE/CutElim.lean), [ADJE/Adjunction.lean](ADJE/Adjunction.lean), etc.) remain strictly parallel without importing each other. `Cut` / `cut_free` / `Multicut` take `[DecidableEq M]` to stay `#eval`-computable, while the `Prop`-valued theorems `Cut_Elimination` and `Cut_Admissible` drop `[DecidableEq M]` and use `classical` internally so they apply to any `Preorder M` (see [Section 4](#4-constructivity-and-axiom-audit)).
   - `Identity_Expansion` ([ADJE/IdExp.lean](ADJE/IdExp.lean)) constructs `atomic_id : (A : Formula m) → ({⟨m, A⟩} ⇒ ⟨m, A⟩)` and lifts it to derivations via `expand_id`, proving `(expand_id 𝒟).isAtomic_Id` without `[DecidableEq M]`.
   - `Subformula_Property` ([ADJE/SFP.lean](ADJE/SFP.lean)) reuses `Formula.SubFormula` (`≺ᶠ`) and `SubDerivation` (`≺ᴰ`) directly via `Relation.ReflTransGen` (`≼ᶠ`, `≼ᴰ`) — one-step preservation (`subDerivation_subFormula`) + 4-line induction, with no extra inductive predicates.
   - Across `Adjoint/`, only the main results (`DoI_Preservation`, `Cut_Admissible`, `Cut_Elimination`, `adjunction`, `Identity_Expansion`, `Subformula_Property`) are declared `theorem`; all helper results are `lemma`.
5. **Multi-calculus namespace, dual notations & future polarity isolation**
   - Each calculus lives in its own namespace (`namespace ADJE`, `namespace ADJI`, `namespace ADJF`) with global system-indexed notations (`⇒ᴱ`, `⊢ᴱ`, `≺ᴰᴱ`, `≺ᴱᶜᵘᵗ`) declared before `scoped` short notations (`⇒`, `⊢`, `≺ᴰ`, `≺ᶜᵘᵗ`), giving clean InfoView printing inside a calculus and zero collisions in cross-calculus proofs.
   - Planned `ADJF/` polarity will be defined as a function `Formula.polarity` inside `ADJF/` rather than changing `Formula.lean`, keeping `Formula` shared across all calculi with zero translation overhead.

---

## 4. Constructivity and Axiom Audit

> **Kernel axioms vs. computational procedures**: `#print axioms` reports `[propext, Classical.choice, Quot.sound]` at the kernel proof-term level, **not** in the proof-transforming procedures themselves. Every `Type`-level algorithm (`Multicut`, `Cut`, `cut_free`, `atomic_id`, `expand_id`, `splitReplicate`, `Derivation.getList`, `Weakening_antecedent`, `Contraction_antecedent`) is **100% computable** — zero `noncomputable`, zero `Classical.choose` / `Quot.out`, zero `sorry`, zero `grind` in project code — and executes directly under `#eval` ([Embeddings/ILL_example.lean](Embeddings/ILL_example.lean)). Only the erased `Prop`-level wrappers `Cut_Elimination` and `Cut_Admissible` use `classical` (`Classical.decEq M`) so they apply to any `Preorder M` without requiring `[DecidableEq M]`.

### Exhaustive Boundary Audit ([Benchmark/CheckAxioms.lean](Benchmark/CheckAxioms.lean))

`auditAxiomBoundary` traverses every reachable `MathProject` constant (including `inductive` constructors and opaque `module` proofs via `Lean.collectAxioms`) and lists every external boundary constant introducing `Classical.choice`. All chains terminate in **`Classical.propDecidable`** (erased `Prop`-level proofs only):

| Theorem | Boundary count | External sources & representative chains |
|---|---:|---|
| `DoI_Preservation`, `Identity_Expansion`, `Subformula_Property` | **2** | `Finset.instPartialOrder`, `Finset.instSetLike` (via `HasSigma`)<br>`→ Multiset.Nodup.ext → List.perm_ext_iff_of_nodup → Classical.propDecidable` |
| `Cut_Elimination`, `Cut_Admissible` | **14 + 1** | • **From `cut_free` / `Multicut` (14)**:<br>&nbsp;&nbsp;– **Finset (2)**: `Finset.instPartialOrder`, `Finset.instSetLike`<br>&nbsp;&nbsp;– **Multiset `erase`/`sub` (7)**: `Multiset.erase`, `Multiset.instSub`, `sub_add_cancel`, … (`→ List.Perm.erase → List.erase_eq_eraseP → Classical.propDecidable`)<br>&nbsp;&nbsp;– **Multiset algebra/ext (4)**: `instAddCancelCommMonoid` (`→ add_right_inj`), `Multiset.ext` (`→ Nat.right_eq_add`), `singleton_eq_cons_iff`, `eq_zero_of_subset_zero`<br>&nbsp;&nbsp;– **`omega` (1)**: `Classical.byContradiction` in `ADJE.mu_more_than_two` / `ADJE.mu_of_ge_one`<br>• **From `Prop`-level wrapper (+1)**: `Classical.propDecidable` via `classical` inside `Cut_Elimination` / `Cut_Admissible` (not used by `Cut`, `cut_free`, or `Multicut` themselves) |

In short: `Classical.choice` enters exclusively through erased `Prop`-level proofs (Lean Core / Mathlib `Finset`, `Multiset`, `omega`, and the `Prop`-only `classical` in `Cut_Elimination`/`Cut_Admissible`), never through any computational step of the cut-elimination or identity-expansion procedures.

---

## 5. Pattern-Matching Benchmarks

Dependent `match` on the 21-constructor `Derivation` inductive generates large auxiliary matchers (`foo.match_k`) + splitters and runs generic `contradictionCore` on unreachable branches. Using `cases`/`case` applies `Derivation.casesOn` directly and prunes impossible branches via `ruleKind`, remaining identically computable while dramatically reducing heartbeats and elaboration time.

### 5a. Isolated Cases vs Match

Source: [Benchmark/MatchVsCase.lean](Benchmark/MatchVsCase.lean) — pure 21-constructor splitting into `Unit` (all branches `exact ()`; `OpKind` is kept `private` inside the benchmark only for `match_par` where simultaneous matching cannot `subst 𝒜` between `𝒟` and `ℰ`):

| # | Strategy | Heartbeats | Wall Time | vs `cases` (hb) |
|---|---|---:|---:|---:|
| 1 | `cases_single` (`cases 𝒟`, 9 arms) | **2,005** | **157 ms** | 1.0× |
| 2 | `match_single` (`match 𝒟`, 9 arms) | 23,557 | 1,070 ms | **11.7×** |
| 3 | `cases_seq` (`cases 𝒟 with` → `cases ℰ with`) | 15,553 | 1,316 ms | 1.04× |
| 4 | `cases_par` (`cases 𝒟; all_goals cases ℰ`) | **14,923** | **1,236 ms** | **1.0×** |
| 5 | `match_seq` (`match 𝒟 with` → `match ℰ with`) | 166,713 | 8,423 ms | **11.2×** |
| 6 | `match_par` (`match 𝒟, ℰ with`, 21×21 matrix) | 686,934 | 29,018 ms | **46.0×** |

Key takeaway: `match` costs **11×–12×** more heartbeats than `cases` for both 1-stage and 2-stage sequential splits, and **46×** for parallel 2-derivation splits — 2-stage `cases_par` (14,923 hb) is lighter than even 1-stage `match_single` (23,557 hb).

### 5b. Full Multicut Proof

Source: [Benchmark/Multicut/Match.lean](Benchmark/Multicut/Match.lean) (`match` on 8 lemmas) vs [Benchmark/Multicut/Cases.lean](Benchmark/Multicut/Cases.lean) (`cases`/`case` throughout + preamble hoisting with `all_goals`):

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

## 6. Lean 4 Pitfalls and Workarounds

<details>
<summary><strong>Click to expand</strong> (<code>Allow</code> / <code>Multiset</code> &amp; <code>Quot</code> / <code>Multicut</code> &amp; <code>cases</code>)</summary>

### `Allow` & Syntax
- **`Allow` & `derive_allow` ([Mode.lean](Mode.lean))**: `Allow` omits `outParam` so multiple `Allow` hypotheses don't shadow each other; for concrete inductive modes, place `derive_allow <ModeType>` right after `HasOperator` (see [Embeddings/ILL.lean](Embeddings/ILL.lean)). Pass `(m := L)` explicitly when an explicit arg appears before `m` is unified (`Tensor_R`, `Imp_L`, `Zero_L`, `Top_R`).
- **Side-condition order & eager `le_rfl` unification**: Passing polymorphic `le_rfl` before derivation arguments eagerly unifies `?l := ?𝒞.mode` or `?𝒜 := ?𝒞` (e.g., `apply Up_L le_rfl` fails — use `apply Up_L` then `exact le_rfl`). Placing main derivations before side conditions (as in `ADJE.Cut 𝒟 ℰ h_doi h_mk`, and planned for `ADJI/`) eliminates this issue.
- **`Allow` inside `match` patterns**: Bind as a named wildcard or variable: `| .Plus_L (plus := _) ... =>` (or `(plus := h)` when passing it to the RHS, as in `cut_with`/`cut_free`).
- **`Top` / `Zero` dot notation**: Collides with typeclasses `Top`/`Zero`; write `Formula.With .Top pL` / `Formula.Plus Zero pL`.
- **Dual system notations (`namespace ADJE`)**: Explicit-system notations (`⇒ᴱ`, `⇒ᴱᶜᵘᵗ`, `⊢ᴱ`, `⊢ᴱᶜᵘᵗ`, `≺ᴰᴱ`, `≼ᴰᴱ`, `≺ᴱᶜᵘᵗ`) are global for cross-system proofs, while short notations (`⇒`, `⇒ᶜᵘᵗ`, `⊢`, `⊢ᶜᵘᵗ`, `≺ᴰ`, `≼ᴰ`, `≺ᶜᵘᵗ`) are `scoped` inside `ADJE` (`open scoped ADJE` or `open ADJE`).
- **Section `variable`s in recursion**: Section `variable`s are fixed across recursive calls; declare varying indices (`{n}`, `{Γ}`, `{𝒞}`, etc.) directly on recursive `def`s (`Multicut`, `cut_with`, `cut_free`, `expand_id`).

### `Multiset` & `Quot`
- **Propositional commutativity**: `{a, b}` parses as `insert a {b}`; use `rw [Multiset.pair_comm]` or `change (a ::ₘ b ::ₘ 0) ⇒ _` before `rw [Multiset.cons_swap]`. (`#eval` erases `Quot.sound` casts cleanly; kernel `rfl` can get stuck on them.)
- **No `contradiction` on `0 = a ::ₘ s`**: `Multiset` is a `Quot`, not an `inductive` type, so `0` and `::ₘ` are not distinct constructors; close `0 = replicate (n + 1) 𝒜 + Γ₂` with `simp only [replicate_succ, cons_add, zero_ne_cons] at hΔ`.
- **Dependent elimination on `SubDerivation`**: Direct `cases h` on `h : 𝒟' ≺ᴰ ⟨Γ, 𝒞, 𝒟⟩` fails due to `Quot` unification; factor via `SubDerivation.of_holdsOnPremises : 𝒟' ≺ᴰ 𝒟 → SubDerivation.holdsOnPremises P 𝒟 → P 𝒟'`.
- **Matching on `ℰ` over `Multiset.replicate`**: Decoupling `(hΔ : Δ = replicate n 𝒜 + Γ₂)` from `(ℰ : Δ ⇒ 𝒞)` avoids `Quot` dependent-elimination failures, `generalize`, and `▸` casts.

### `Multicut`, `CutIH` & `cases`
- **`dsimp only` after `subst 𝒜` in `principal`**: Run `dsimp only at h_doi h_mk ...` so `⟨m, A.Imp B⟩.mode` reduces to `m`; otherwise calling `ih` with `h_mk` eagerly unifies `?φ` with `⟨m, A.Imp B⟩` instead of subformulas `A`/`B`.
- **`case` binder alignment & `subst Γ₂`**: `case tag x₁ ... xₖ` renames the last `k` inaccessible variables. When hoisting `subst` into `all_goals` before `case` (as in `principal_one`), use `subst Γ₂` rather than `subst hΔ` so `Δ'` (`Γ✝`) is preserved and `case` binder positions stay aligned.
- **`DoI` (`≥ₘ`) algebraic lemmas ([DoI.lean](DoI.lean))**: Using `DoI.head`, `DoI.of_cons`, `DoI.cons`, `DoI.add`, `DoI.trans` etc. directly replaces `grind` across `Multicut.lean` with zero `Classical.byContradiction` overhead and faster elaboration.
- **Inferring `n'` in `CutIH` / `iff_two`**: Pass `have h_mu' : n + 1 ∈ μ m := ...` upfront and specify `(n := n + 2)` in `iff_two (n := n + 2) (by omega) m`.
- **Generalizing endpoints before `ReflTransGen` induction**: Use `suffices ∀ {d₁ d₂ : MDerivation M}, d₁ ≼ᴰ d₂ → ... from this ...` so `induction` runs on free variables `d₁, d₂` rather than concrete `⟨Γ, 𝒞, 𝒟⟩` terms (`DoI_Preservation`, `Subformula_Property`).
- **Eager unification on `.mode` & casts (`▸`)**: Extract `have hm := h_doi _ (mem_cons_self _ _); exact hm` when the goal contains an unreduced `⟨m, A.Plus B⟩.mode`, and use `refine (isAtomic_Id_cast _ _).mpr ?_` (default transparency) instead of `rw`/`simp` (reducible transparency) across `▸` casts between `{x}` and `x ::ₘ 0`.

</details>

---

## 7. Conventions and VS Code Unicode Input

**Naming**: `A, B : Formula m` (`principal`) · `α, β : Formula l` (commutative) · `𝒜, ℬ, 𝒞, φ : MFormula M` · `𝒟, ℰ : Derivation` · `Γ, Δ, Φ : Multiset (MFormula M)`.

| Symbol | Meaning | Input (VS Code) | Source |
|---|---|---|---|
| `𝖶`, `𝖢` | `StLabel.W`, `StLabel.C` | `\weak`, `\cont` | Custom |
| `≥ₘ`, `::ₘ` | Mode independence, `Multiset.cons` | `\>=m`, `\::m` | Custom |
| `≺ᶠ`, `≺ᴰ`, `≺ᴰᴱ` (`≺ᴰᴵ`, `≺ᴰꟳ`) | `SubFormula`, `SubDerivation` (scoped / system-indexed) | `\<f`, `\<D`, `\<DE` (`\<DI`, `\<DF`) | Custom |
| `≺ᶜᵘᵗ`, `≺ᴱᶜᵘᵗ` (`≺ᴵᶜᵘᵗ`) | Cut termination order (scoped / system-indexed) | `\<cut`, `\<Ecut` (`\<Icut`) | Custom |
| `⇒ᴱ`, `⊢ᴱ` (`⇒ᴵ`, `⊢ᴵ`, `⇒ꟳ`, `⊢ꟳ`) | System-indexed derivations & provability | `\adje`, `\ADJE` (`\adji`, `\ADJI`, `\adjf`, `\ADJF`) | Custom |
| `≼ᶠ`, `≼ᴰ`, `≼ᴰᴱ` | `ReflTransGen` of `SubFormula` / `SubDerivation` | `\preceq` + `\^f` / `\^D` / `\^DE` | Built-in |
| `⇒`, `⇒ᶜᵘᵗ`, `⊢`, `⊢ᶜᵘᵗ` | Scoped derivations & provability (`⇒ᴱᶜᵘᵗ`, `⊢ᴱᶜᵘᵗ` via `+ \^cut`) | `\=>`, `\|-` (+ `\^cut`) | Built-in |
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
    "<DE": "≺ᴰᴱ",
    "<DI": "≺ᴰᴵ",
    "<DF": "≺ᴰꟳ",
    "<cut": "≺ᶜᵘᵗ",
    "<Ecut": "≺ᴱᶜᵘᵗ",
    "<Icut": "≺ᴵᶜᵘᵗ",
    "adje": "⇒ᴱ",
    "ADJE": "⊢ᴱ",
    "adji": "⇒ᴵ",
    "ADJI": "⊢ᴵ",
    "adjf": "⇒ꟳ",
    "ADJF": "⊢ꟳ"
  }
}
```

</details>

---

## 8. References

- [1] Klaas Pruiksma, Willow Chargin, Frank Pfenning, and Jason Reed, 2018. *Adjoint Logic*. https://www.scs.cmu.edu/afs/cs.cmu.edu/Web/People/fp/papers/adjoint18b.pdf
- [2] Klaas Pruiksma, 2024. *Adjoint Logic with Applications*. https://kilthub.cmu.edu/articles/thesis/Adjoint_Logic_with_Applications/25900861?file=46537438
