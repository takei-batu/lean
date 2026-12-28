import MathProject.ProofTheory.Adjoint.ADJE.Basic

/-!
# Subformula Property for ADJE

One-step subformula preservation (`subDerivation_subFormula`) and
`Subformula_Property` for cut-free ADJE derivations.
-/

namespace ADJE

open Multiset

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]

/-- One-step subformula preservation: every formula in the conclusion sequent of an immediate
subderivation `d₁ ≺ᴰ d₂` is a subformula of some formula in the conclusion sequent of `d₂`. -/
lemma subDerivation_subFormula {d₁ d₂ : MDerivation M} (h : d₁ ≺ᴰ d₂) :
  ∀ φ ∈ d₁.succedent ::ₘ d₁.antecedent, ∃ ψ ∈ d₂.succedent ::ₘ d₂.antecedent, φ ≼ᶠ ψ := by
  intro φ hφ
  cases h <;> dsimp only at hφ ⊢ <;> simp only [mem_cons] at hφ
  case weakening =>
    rcases hφ with rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case contraction =>
    rcases hφ with rfl | rfl | rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case plus_L_1 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.plus_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case plus_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.plus_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case plus_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.plus_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case plus_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.plus_right _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case with_L_1 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.with_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case with_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.with_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case with_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.with_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case with_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.with_right _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case tensor_L =>
    rcases hφ with rfl | rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.tensor_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.tensor_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case tensor_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.tensor_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case tensor_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.tensor_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case one_L =>
    rcases hφ with rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case imp_L_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.imp_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case imp_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.imp_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case imp_R =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.imp_right _ _)⟩
    · exact ⟨_, mem_cons_self _ _, .single (.imp_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case down_L =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.down _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case down_R =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.down _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case up_L =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.up _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case up_R =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.up _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩

/-- Subformula Property for cut-free ADJE:
every formula occurring in any subderivation of `𝒟 : Γ ⇒ 𝒞` is a subformula of
some formula in the conclusion sequent `Γ ⇒ 𝒞`. -/
theorem Subformula_Property
    {Γ Γ' : Multiset (MFormula M)} {𝒞 𝒞' : MFormula M}
    {𝒟 : Γ ⇒ 𝒞} {𝒟' : Γ' ⇒ 𝒞'}
    (h : (⟨Γ', 𝒞', 𝒟'⟩ : MDerivation M) ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩) :
    ∀ φ ∈ 𝒞' ::ₘ Γ', ∃ ψ ∈ 𝒞 ::ₘ Γ, φ ≼ᶠ ψ := by
  suffices ∀ {d₁ d₂ : MDerivation M}, d₁ ≼ᴰ d₂ →
    ∀ φ ∈ d₁.succedent ::ₘ d₁.antecedent, ∃ ψ ∈ d₂.succedent ::ₘ d₂.antecedent, φ ≼ᶠ ψ from
    this h
  intro d₁ d₂ hsub
  induction hsub with
  | refl =>
    intro φ hφ
    exact ⟨φ, hφ, .refl⟩
  | tail _ hstep ih =>
    intro φ hφ
    rcases ih φ hφ with ⟨χ, hχ, hφχ⟩
    rcases subDerivation_subFormula hstep χ hχ with ⟨ψ, hψ, hχψ⟩
    exact ⟨ψ, hψ, hφχ.trans hχψ⟩

end ADJE
