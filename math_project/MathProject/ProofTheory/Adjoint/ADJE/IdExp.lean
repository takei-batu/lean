import MathProject.ProofTheory.Adjoint.ADJE.Basic

/-!
# Identity Expansion for ADJE

Formula-level atomic identity construction (`atomic_id`, `atomic_id_isAtomic_Id`),
derivation-level identity expansion (`expand_id`, `expand_id_isAtomic_Id`),
and Theorem 3 (`Identity_Expansion`).
-/

namespace ADJE

open Multiset Derivation

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {Γ : Multiset (MFormula M)} {𝒞 : MFormula M}

/-! ### Step 1: Formula-level atomic identity (`{⟨m, A⟩} ⇒ ⟨m, A⟩`) -/

/-- Construct a cut-free derivation `{⟨m, A⟩} ⇒ ⟨m, A⟩` for any formula `A : Formula m`
using `Identity` only at atomic propositions. -/
def atomic_id {m : M} : (A : Formula m) → ({⟨m, A⟩} ⇒ ⟨m, A⟩)
  | .Atom (atom := _) _ => .Identity
  | .One (one := h) => .One_L (one := h) (.One_R (one := h))
  | .Zero (zero := h) => .Zero_L (zero := h) []
  | .Top (top := h) => .Top_R (top := h) [⟨m, .Top (top := h)⟩]
  | .Plus (plus := h) A B =>
    .Plus_L (plus := h)
      (.Plus_R_1 (plus := h) (atomic_id A))
      (.Plus_R_2 (plus := h) (atomic_id B))
  | .With (with_ := h) A B =>
    .With_R (with_ := h)
      (.With_L_1 (with_ := h) (atomic_id A))
      (.With_L_2 (with_ := h) (atomic_id B))
  | .Tensor (tensor := h) A B =>
    .Tensor_L (tensor := h)
      (.Tensor_R (tensor := h) {⟨m, A⟩} {⟨m, B⟩} (atomic_id A) (atomic_id B))
  | .Imp (imp := h) A B =>
    .Imp_R (imp := h)
      (cons_swap (⟨m, A.Imp B⟩ : MFormula M) ⟨m, A⟩ 0 ▸
        .Imp_L (imp := h) {⟨m, A⟩} 0
          (fun x hx => by simp only [mem_singleton] at hx; rw [hx])
          (atomic_id A) (atomic_id B))
  | .Down (down := hd) hle A =>
    .Down_L (down := hd) (h := hle)
      (.Down_R (down := hd) (h := hle)
        (fun x hx => by simp only [cons_zero, mem_singleton] at hx; rw [hx])
        (atomic_id A))
  | .Up (up := hu) hle A =>
    .Up_R (up := hu) (h := hle) (.Up_L (up := hu) (h := hle) le_rfl (atomic_id A))

private lemma isAtomic_Id_cast {Γ₁ Γ₂ : Multiset (MFormula M)} {𝒞 : MFormula M}
  (h : Γ₁ = Γ₂) (𝒟 : Γ₁ ⇒ 𝒞) :
  (h ▸ 𝒟).isAtomic_Id ↔ 𝒟.isAtomic_Id := by
  subst h; rfl

/-- `atomic_id A` uses `Identity` only at atomic propositions. -/
lemma atomic_id_isAtomic_Id {m : M} (A : Formula m) :
  (atomic_id A).isAtomic_Id := by
  induction A <;>
  simp only [atomic_id, isAtomic_Id, Formula.isAtomic, cons_zero, and_self, *]
  refine (isAtomic_Id_cast _ _).mpr ?_
  simp only [isAtomic_Id, cons_zero, and_self, *]

/-! ### Step 2: Derivation-level identity expansion (`(Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)`) -/

/-- Replace every `Identity` in a cut-free derivation with `atomic_id`. -/
def expand_id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)
  | .Identity (𝒜 := 𝒜) => atomic_id 𝒜.formula
  | .Weakening h 𝒟 => .Weakening h (expand_id 𝒟)
  | .Contraction h 𝒟 => .Contraction h (expand_id 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (expand_id 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (expand_id 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (expand_id 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (expand_id 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (expand_id 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (expand_id 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (expand_id 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (expand_id 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (expand_id 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (expand_id 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (expand_id 𝒟)

/-- `expand_id 𝒟` uses `Identity` only at atomic propositions. -/
lemma expand_id_isAtomic_Id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (𝒟 : Γ ⇒ 𝒞) :
  (expand_id 𝒟).isAtomic_Id := by
  induction 𝒟 <;> simp [expand_id, atomic_id_isAtomic_Id, *]

/-! ### Step 3: Main theorem -/

/-- Identity Expansion for cut-free ADJE (Theorem 3):
every provable sequent has a cut-free derivation using `Identity` only at atomic propositions. -/
theorem Identity_Expansion : (Γ ⊢ 𝒞) → ∃ 𝒟 : Γ ⇒ 𝒞, 𝒟.isAtomic_Id := by
  intro ⟨_, ⟨𝒟⟩⟩
  exact ⟨expand_id 𝒟, expand_id_isAtomic_Id 𝒟⟩

end ADJE
