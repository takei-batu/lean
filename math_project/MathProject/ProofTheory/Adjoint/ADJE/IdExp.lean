import MathProject.ProofTheory.Adjoint.ADJE.Basic

/-!
# Identity Expansion for ADJE

Formula-level atomic identity construction (`atomic_id`, `atomic_id_isAtomic`),
derivation-level identity expansion (`expand_id`, `expand_id_isAtomic`),
and Theorem 3 (`Identity_Expansion`).
-/

namespace ADJE

open Multiset Derivation

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {Γ : Multiset (MFormula M)} {𝒞 : MFormula M}

@[simp]
def Formula.isAtomic {m : M} : Formula m → Prop
  | .Atom (atom := _) _ => True
  | _ => False

/-- Every `Identity` rule in `𝒟` is applied only to an atomic proposition. -/
@[simp]
def Derivation.isAtomic {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → Prop
  | .Identity (𝒜 := ⟨_, A⟩) => Formula.isAtomic A
  | .Zero_L (zero := _) _
  | .Top_R (top := _) _
  | .One_R (one := _)
    => True
  | .Weakening _ 𝒟 | .Contraction _ 𝒟
  | .Plus_R_1 (plus := _) 𝒟 | .Plus_R_2 (plus := _) 𝒟
  | .With_L_1 (with_ := _) 𝒟 | .With_L_2 (with_ := _) 𝒟
  | .Tensor_L (tensor := _) 𝒟
  | .One_L (one := _) 𝒟
  | .Imp_R (imp := _) 𝒟
  | .Down_L (down := _) 𝒟 | .Down_R (down := _) _ 𝒟
  | .Up_L (up := _) _ 𝒟 | .Up_R (up := _) 𝒟
    => 𝒟.isAtomic
  | .Plus_L (plus := _) 𝒟₁ 𝒟₂
  | .With_R (with_ := _) 𝒟₁ 𝒟₂
  | .Tensor_R (tensor := _) _ _ 𝒟₁ 𝒟₂
  | .Imp_L (imp := _) _ _ _ 𝒟₁ 𝒟₂
    => 𝒟₁.isAtomic ∧ 𝒟₂.isAtomic

/-! ### Step 1: Formula-level atomic identity (`{⟨m, A⟩} ⇒ ⟨m, A⟩`) -/

/-- Construct a cut-free derivation `{⟨m, A⟩} ⇒ ⟨m, A⟩` for any formula `A : Formula m`
using `Identity` only at atomic propositions. -/
def atomic_id {m : M} : (A : Formula m) → ({⟨m, A⟩} ⇒ ⟨m, A⟩)
  | .Atom (atom := _) _ => .Identity
  | .One (one := _) => .One_L (.One_R)
  | .Zero (zero := _) => .Zero_L []
  | .Top (top := _) => .Top_R [⟨m, .Top⟩]
  | .Plus (plus := _) A B =>
    .Plus_L (.Plus_R_1 (atomic_id A)) (.Plus_R_2 (atomic_id B))
  | .With (with_ := _) A B =>
    .With_R (.With_L_1 (atomic_id A)) (.With_L_2 (atomic_id B))
  | .Tensor (tensor := _) A B =>
    .Tensor_L (.Tensor_R {⟨m, A⟩} {⟨m, B⟩} (atomic_id A) (atomic_id B))
  | .Imp (imp := _) A B =>
    .Imp_R
      (cons_swap (α := MFormula M) ⟨m, A.Imp B⟩ ⟨m, A⟩ 0 ▸
      .Imp_L {⟨m, A⟩} 0 DoI.refl (atomic_id A) (atomic_id B))
  | .Down (down := _) _ A =>
    .Down_L (.Down_R (DoI.refl) (atomic_id A))
  | .Up (up := _) _ A =>
    .Up_R (.Up_L le_rfl (atomic_id A))

private lemma isAtomic_cast {Γ₁ Γ₂ : Multiset (MFormula M)} {𝒞 : MFormula M}
  (h : Γ₁ = Γ₂) (𝒟 : Γ₁ ⇒ 𝒞) :
  (h ▸ 𝒟).isAtomic ↔ 𝒟.isAtomic := by
  subst h; rfl

/-- `atomic_id A` uses `Identity` only at atomic propositions. -/
lemma atomic_id_isAtomic {m : M} (A : Formula m) :
  (atomic_id A).isAtomic := by
  induction A <;>
  simp only [atomic_id, Derivation.isAtomic, Formula.isAtomic, cons_zero, and_self, *]
  refine (isAtomic_cast _ _).mpr ?_
  simp only [Derivation.isAtomic, cons_zero, and_self, *]

/-! ### Step 2: Derivation-level identity expansion (`(Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)`) -/

/-- Replace every `Identity` in a cut-free derivation with `atomic_id`. -/
def expand_id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)
  | .Identity (𝒜 := ⟨_, A⟩) => atomic_id A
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
lemma expand_id_isAtomic {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (𝒟 : Γ ⇒ 𝒞) :
  (expand_id 𝒟).isAtomic := by
  induction 𝒟 <;> simp [expand_id, atomic_id_isAtomic, *]

/-! ### Step 3: Main theorem -/

/-- Identity Expansion for cut-free ADJE (Theorem 3):
every provable sequent has a cut-free derivation using `Identity` only at atomic propositions. -/
theorem Identity_Expansion : (Γ ⊢ 𝒞) → ∃ 𝒟 : Γ ⇒ 𝒞, 𝒟.isAtomic := by
  intro ⟨𝒟, _⟩
  exact ⟨expand_id 𝒟, expand_id_isAtomic 𝒟⟩

end ADJE
