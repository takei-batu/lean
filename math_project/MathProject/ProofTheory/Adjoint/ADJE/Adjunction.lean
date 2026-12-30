import MathProject.ProofTheory.Adjoint.ADJE.Multicut

/-! Adjunction Property -/

namespace ADJE

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {l m : M} {l_le_m : l ≤ m}

open DoI Derivation

lemma id_down {A : Formula m} [Allow (𝒪 l).down] :
  {⟨m, A⟩} ⊢ ⟨l, .Down l_le_m A⟩ :=
  ⟨.Down_R refl .Identity, singleton l_le_m⟩

lemma id_up {B : Formula l} [Allow (𝒪 m).up] :
  {⟨m, .Up l_le_m B⟩} ⊢ ⟨l, B⟩ :=
  ⟨.Up_L (h := l_le_m) le_rfl .Identity, singleton l_le_m⟩

variable {A : Formula m} [Allow (𝒪 l).down]
variable {B : Formula l} [Allow (𝒪 m).up]

lemma adjunction_mp (h : {⟨l, .Down l_le_m A⟩} ⊢ ⟨l, B⟩) :
  {⟨m, A⟩} ⊢ ⟨m, .Up l_le_m B⟩ := by
  have h₁ := Cut_Admissible (id_down (l_le_m := l_le_m) (A := A)) h
  rw [add_zero] at h₁
  obtain ⟨𝒟, _⟩ := h₁
  exact ⟨.Up_R 𝒟, refl⟩

lemma adjunction_mpr (h : {⟨m, A⟩} ⊢ ⟨m, .Up l_le_m B⟩) :
  {⟨l, .Down l_le_m A⟩} ⊢ ⟨l, B⟩ := by
  have h₁ := Cut_Admissible h (id_up (l_le_m := l_le_m) (B := B))
  rw [add_zero] at h₁
  obtain ⟨𝒟, _⟩ := h₁
  exact ⟨.Down_L 𝒟, refl⟩

theorem adjunction : {⟨l, .Down l_le_m A⟩} ⊢ ⟨l, B⟩ ↔ {⟨m, A⟩} ⊢ ⟨m, .Up l_le_m B⟩ :=
  ⟨adjunction_mp, adjunction_mpr⟩

end ADJE
