import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula

/-!
# Multiset-based ADJE Derivation (`ADJE`)

ADJE sequent calculus (all 21 rules) over `Multiset (MFormula M) → MFormula M → Type`,
with generalized `Weakening'` and `Contraction'` (skeleton) and concrete examples.
-/

open Formula
open scoped Multiset

variable {M : Type} [Preorder M]

/-- Declaration of independence on `Multiset`: `Γ ≥ᵐ k ↔ ∀ 𝒜 ∈ Γ, 𝒜.1 ≥ k`. -/
abbrev MDoI [HasOperator M] (Γ : Multiset (MFormula M)) (k : M) : Prop :=
  ∀ 𝒜 ∈ Γ, 𝒜.1 ≥ k

infix:50 " ≥ᵐ " => MDoI

/-- Sequent derivation for ADJE over `Multiset`. -/
inductive Derivation [HasSigma M] [HasOperator M] :
Multiset (MFormula M) → MFormula M → Type where
/- Identity -/
| Identity {A : MFormula M} :
  Derivation {A} A
/- Structural -/
| Weakening {A C : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝒲 ∈ σ A.1) → Derivation Γ C → Derivation (A ::ₘ Γ) C
| Contraction {A C : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝒞 ∈ σ A.1) → Derivation (A ::ₘ A ::ₘ Γ) C → Derivation (A ::ₘ Γ) C
/- Plus and Zero -/
| Plus_L {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) C → Derivation (⟨m, B⟩ ::ₘ Γ) C → Derivation (⟨m, A.Plus B⟩ ::ₘ Γ) C
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {C : MFormula M} {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, Zero⟩ ::ₘ Γ) C
-- no Zero_R
/- With and Top -/
| With_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) C → Derivation (⟨m, A.With B⟩ ::ₘ Γ) C
| With_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, B⟩ ::ₘ Γ) C → Derivation (⟨m, A.With B⟩ ::ₘ Γ) C
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.With B⟩
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, Top⟩
/- Tensor and One -/
| Tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ) C → Derivation (⟨m, A.Tensor B⟩ ::ₘ Γ) C
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  Derivation Φ₁ ⟨m, A⟩ → Derivation Φ₂ ⟨m, B⟩ → Derivation (Φ₁ + Φ₂) ⟨m, A.Tensor B⟩
| One_L {m : M} [one : Allow (𝒪 m).one] {C : MFormula M} {Γ : Multiset (MFormula M)} :
  Derivation Γ C → Derivation (⟨m, One⟩ ::ₘ Γ) C
| One_R {m : M} [one : Allow (𝒪 m).one] :
  Derivation 0 ⟨m, One⟩
/- Imp -/
| Imp_L {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {C : MFormula M}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  (side : Φ₁ ≥ᵐ m) → Derivation Φ₁ ⟨m, A⟩ → Derivation (⟨m, B⟩ ::ₘ Φ₂) C →
  Derivation (⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂)) C
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩ → Derivation Γ ⟨m, A.Imp B⟩
/- Shift -/
| Down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨l, A⟩ ::ₘ Γ) C → Derivation (⟨m, Down h A⟩ ::ₘ Γ) C
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  (side : Γ ≥ᵐ l) → Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Down h A⟩
| Up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {C : MFormula M}
  {Γ : Multiset (MFormula M)} :
  (side : l ≥ C.1) → Derivation (⟨l, A⟩ ::ₘ Γ) C → Derivation (⟨m, Up h A⟩ ::ₘ Γ) C
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Up h A⟩

infix:45 " ⇒ " => Derivation

/-- Admissibility of generalized Weakening over `Multiset`. -/
def Weakening' [HasSigma M] [HasOperator M] {C : MFormula M} {Γ₁ Γ : Multiset (MFormula M)}
  (h : ∀ x ∈ Γ₁, 𝒲 ∈ σ x.1) :
  (Γ ⇒ C) → ((Γ₁ + Γ) ⇒ C) := by
  sorry

/-- Admissibility of generalized Contraction over `Multiset`. -/
def Contraction' [HasSigma M] [HasOperator M] {C : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (h : ∀ x ∈ Γ₁, 𝒞 ∈ σ x.1) :
  (((Γ₁ + Γ₁) + Γ₂) ⇒ C) → ((Γ₁ + Γ₂) ⇒ C) := by
  sorry

-- =============================================================================
-- Concrete Examples
-- =============================================================================

section Test

open Multiset Formula LNLMode Derivation

/-- `A ⊕ B ⊢ A ⊕ B` -/
example (A B : Formula L) : {⟨L, A.Plus B⟩} ⇒ ⟨L, A.Plus B⟩ := by
  apply Identity

/-- `A ⊕ B ⊢ B ⊕ A` -/
example (A B : Formula L) : {⟨L, A.Plus B⟩} ⇒ ⟨L, B.Plus A⟩ := by
  apply Plus_L
  · apply Plus_R_2; apply Identity
  · apply Plus_R_1; apply Identity

/-- `A ⊗ B ⊢ B ⊗ A` -/
example (A B : Formula L) : {⟨L, A.Tensor B⟩} ⇒ ⟨L, B.Tensor A⟩ := by
  apply Tensor_L
  rw [Multiset.cons_swap]
  refine Tensor_R (m := L) {⟨L, B⟩} {⟨L, A⟩} ?_ ?_
  · apply Identity
  · apply Identity

/-- `A, A ⊸ B ⊢ B` -/
example (A B : Formula L) : {⟨L, A⟩, ⟨L, A.Imp B⟩} ⇒ ⟨L, B⟩ := by
  rw [Multiset.pair_comm]
  refine Imp_L (m := L) {⟨L, A⟩} 0 ?_ ?_ ?_
  · intro x hx; simp at hx; rw [hx]
  · apply Identity
  · apply Identity

/-- `⊢ A ⊸ B ⊸ (A ⊗ B)` -/
example (A B : Formula L) : (0 : Multiset (MFormula LNLMode)) ⇒ ⟨L, A.Imp (B.Imp (A.Tensor B))⟩ := by
  apply Imp_R; apply Imp_R
  rw [Multiset.cons_swap]
  refine Tensor_R (m := L) {⟨L, A⟩} {⟨L, B⟩} ?_ ?_
  · apply Identity
  · apply Identity

/-- `↑A : U ⊢ A ⊗ A : L` -/
example (A : Formula L) : {⟨U, Up L_le_U A⟩} ⇒ ⟨L, A.Tensor A⟩ := by
  refine Contraction (A := ⟨U, Up L_le_U A⟩) ?_ ?_
  · dsimp; decide
  · refine Tensor_R (m := L) {⟨U, Up L_le_U A⟩} {⟨U, Up L_le_U A⟩} ?_ ?_
    · apply Up_L
      · exact le_rfl
      · apply Identity
    · apply Up_L
      · exact le_rfl
      · apply Identity

/-- `A : U, B : L ⊢ B` -/
example (A : Formula U) (B : Formula L) : {⟨U, A⟩, ⟨L, B⟩} ⇒ ⟨L, B⟩ := by
  refine Weakening (A := ⟨U, A⟩) ?_ ?_
  · dsimp; decide
  · apply Identity

/-- `↓A ⊢ ↓A` -/
example (A : Formula U) : {⟨L, Down L_le_U A⟩} ⇒ ⟨L, Down L_le_U A⟩ := by
  apply Down_L
  apply Down_R
  · intro x hx; simp at hx; rw [hx]
  · apply Identity

end Test
