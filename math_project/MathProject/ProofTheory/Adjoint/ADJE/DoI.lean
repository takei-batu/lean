import MathProject.ProofTheory.Adjoint.ADJE.Basic

/-!
# Declaration of Independence Preservation for ADJE

One-step preservation (`subDerivation_doi`) and bottom-up `DoI_Preservation`
for cut-free ADJE derivations (`Γ ≥ₘ 𝒞.mode` propagates to all subderivations `≼ᴰ`).
-/

namespace ADJE

open Multiset

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]

/-- One-step bottom-up Declaration of Independence preservation:
if `d₁ ≺ᴰ d₂` and the conclusion of `d₂` satisfies DoI, then so does `d₁`. -/
lemma subDerivation_doi {d₁ d₂ : MDerivation M} (h : d₁ ≺ᴰ d₂)
  (h_doi : d₂.antecedent ≥ₘ d₂.succedent.mode) : d₁.antecedent ≥ₘ d₁.succedent.mode := by
  cases h <;> dsimp only at h_doi ⊢
  case weakening => exact fun x hx => h_doi x (mem_cons_of_mem hx)
  case contraction =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact h_doi _ (mem_cons_self _ _)
    · exact h_doi x hx
  case plus_L_1 | plus_L_2 | with_L_1 | with_L_2 =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · exact h_doi x (mem_cons_of_mem hx)
  case plus_R_1 | plus_R_2 | with_R_1 | with_R_2 => exact h_doi
  case tensor_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · rcases mem_cons.mp hx with rfl | hx
      · have hm := h_doi _ (mem_cons_self _ _); exact hm
      · exact h_doi x (mem_cons_of_mem hx)
  case tensor_R_1 => exact fun x hx => h_doi x (mem_add.mpr (Or.inl hx))
  case tensor_R_2 => exact fun x hx => h_doi x (mem_add.mpr (Or.inr hx))
  case one_L => exact fun x hx => h_doi x (mem_cons_of_mem hx)
  case imp_L_1 => assumption
  case imp_L_2 =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · exact h_doi x (mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
  case imp_R =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact h_doi x hx
  case down_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _)
      exact le_trans hm (by assumption)
    · exact h_doi x (mem_cons_of_mem hx)
  case down_R => assumption
  case up_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · assumption
    · exact h_doi x (mem_cons_of_mem hx)
  case up_R =>
    intro x hx
    exact le_trans (by assumption) (h_doi x hx)

/-- Bottom-up Declaration of Independence preservation for ADJE:
if the conclusion `Γ ⇒ 𝒞` satisfies `Γ ≥ₘ 𝒞.mode` (as required by `Γ ⊢ 𝒞`),
then every subderivation `⟨Γ', 𝒞', 𝒟'⟩ ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩` also satisfies `Γ' ≥ₘ 𝒞'.mode`. -/
theorem DoI_Preservation
    {Γ Γ' : Multiset (MFormula M)} {𝒞 𝒞' : MFormula M}
    {𝒟 : Γ ⇒ 𝒞} {𝒟' : Γ' ⇒ 𝒞'}
    (h_doi : Γ ≥ₘ 𝒞.mode)
    (h_sub : (⟨Γ', 𝒞', 𝒟'⟩ : MDerivation M) ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩) :
    Γ' ≥ₘ 𝒞'.mode := by
  suffices ∀ {d₁ d₂ : MDerivation M}, d₁ ≼ᴰ d₂ →
    d₂.antecedent ≥ₘ d₂.succedent.mode → d₁.antecedent ≥ₘ d₁.succedent.mode from
    this h_sub h_doi
  intro d₁ d₂ hsub
  induction hsub with
  | refl => exact id
  | tail _ hstep ih => exact fun h₂ => ih (subDerivation_doi hstep h₂)

end ADJE
