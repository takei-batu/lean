import MathProject.ProofTheory.Adjoint.ADJI.Basic

/-!
# ADJI Tests: Independence of `α` and `β` in `Imp_L`

Two abstract-mode examples (requiring only `𝖢 ∈ σ m`, no concrete mode and no `𝖶 ∈ σ m`):
1. `α = true, β = false`: `((p ⊕ (p ⊸ q)) ⊸ q) ⇒ q`
2. `α = false, β = true`: `a, b, c, ((a ⊕ b) ⊸ (c ⊸ c)) ⇒ c`
-/

namespace ADJITest

open Formula Multiset ADJI DoI

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]
variable {m : M} [Allow (𝒪 m).imp] [Allow (𝒪 m).plus]

-- /-- Example 1 (`α = true, β = false`):
-- `((p ⊕ (p ⊸ q)) ⊸ q) ⇒ q` using only `𝖢 ∈ σ m` (no weakening). -/
-- example (hC : 𝖢 ∈ σ m) (p q : Formula m) :
--     let F : Formula m := (p.Plus (p.Imp q)).Imp q
--     ({⟨m, F⟩} : Multiset (MFormula M)) ⇒ ⟨m, q⟩ := by
--   intro F
--   refine .Imp_L (m := m) true false 0 0 0 ?_ ?_ DoI.zero (by simp [sigma_antecedent_zero]) hC
--   · -- Left premise (`α = true`): `{⟨m, F⟩} ⇒ ⟨m, p ⊕ (p ⊸ q)⟩`
--     apply Derivation.Plus_R_2
--     apply Derivation.Imp_R
--     -- Goal: `(⟨m, p⟩ ::ₘ {⟨m, F⟩}) ⇒ ⟨m, q⟩`
--     refine .Imp_L (m := m) (A := p.Plus (p.Imp q)) (B := q) false false {⟨m, p⟩} 0 0
--       ?_ ?_ (by rw [add_zero]; exact DoI.refl) (by simp [sigma_antecedent_zero])
--       (hΓ := by simp only [add_zero, ← singleton_add]; ac_rfl)
--     · -- `{⟨m, p⟩} ⇒ ⟨m, p ⊕ (p ⊸ q)⟩`
--       apply Derivation.Plus_R_1
--       exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--     · -- `{⟨m, q⟩} ⇒ ⟨m, q⟩`
--       exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--   · -- Right premise (`β = false`): `{⟨m, q⟩} ⇒ ⟨m, q⟩`
--     exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])

-- /-- Example 2 (`α = false, β = true`):
-- `a, b, c, ((a ⊕ b) ⊸ (c ⊸ c)) ⇒ c` using only `𝖢 ∈ σ m` (no weakening). -/
-- example (hC : 𝖢 ∈ σ m) (a b c : Formula m) :
--     let F : Formula m := (a.Plus b).Imp (c.Imp c)
--     (⟨m, a⟩ ::ₘ ⟨m, b⟩ ::ₘ ⟨m, c⟩ ::ₘ {⟨m, F⟩} : Multiset (MFormula M)) ⇒ ⟨m, c⟩ := by
--   intro F
--   refine .Imp_L (m := m) (A := a.Plus b) (B := c.Imp c)
--     false true {⟨m, a⟩} 0 (⟨m, b⟩ ::ₘ {⟨m, c⟩})
--     ?_ ?_ (by rw [add_zero]; exact DoI.refl) (by simp [sigma_antecedent_zero])
--     (hβ := hC) (hΓ := by simp only [add_zero, ← singleton_add]; ac_rfl)
--   · -- Left premise (`α = false`): `{⟨m, a⟩} ⇒ ⟨m, a ⊕ b⟩`
--     apply Derivation.Plus_R_1
--     exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--   · -- Right premise (`β = true`): `c ⊸ c, F, b, c ⇒ c`
--     refine .Imp_L (m := m) (A := c) (B := c)
--       false false {⟨m, c⟩} 0 (⟨m, F⟩ ::ₘ {⟨m, b⟩})
--       ?_ ?_ (by rw [add_zero]; exact DoI.refl) (by simp [sigma_antecedent_zero])
--       (hΓ := by simp only [zero_add, add_zero, ← singleton_add]; ac_rfl)
--     · -- `{⟨m, c⟩} ⇒ ⟨m, c⟩`
--       exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--     · -- `c, F, b ⇒ c`: second use of `F` (consuming `b`)
--       refine .Imp_L (m := m) (A := a.Plus b) (B := c.Imp c)
--         false false {⟨m, b⟩} 0 {⟨m, c⟩}
--         ?_ ?_ (by rw [add_zero]; exact DoI.refl) (by simp [sigma_antecedent_zero])
--         (hΓ := by simp only [zero_add, add_zero, ← singleton_add]; ac_rfl)
--       · -- `{⟨m, b⟩} ⇒ ⟨m, a ⊕ b⟩`
--         apply Derivation.Plus_R_2
--         exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--       · -- `c ⊸ c, c ⇒ c`
--         refine .Imp_L (m := m) (A := c) (B := c)
--           false false {⟨m, c⟩} 0 0
--           ?_ ?_ (by rw [add_zero]; exact DoI.refl) (by simp [sigma_antecedent_zero])
--           (hΓ := by simp only [zero_add, add_zero, ← singleton_add]; ac_rfl)
--         · exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])
--         · exact .Identity (Γ' := 0) (by simp [sigma_antecedent_zero])

example (hC : 𝖢 ∈ σ m) (a b c : Formula m) :
  ({⟨m, a⟩, ⟨m, b⟩, ⟨m, c⟩, ⟨m, (a.Plus b).Imp (c.Imp c)⟩} : Multiset (MFormula M)) ⇒ ⟨m, c⟩ := by
  refine .Imp_L (a.Plus b) (c.Imp c) false true {⟨m, a⟩} 0 {⟨m, b⟩, ⟨m, c⟩} ?_ ?_
  · exact .Plus_R_1 .Identity
  · refine .Imp_L (a.Plus b) (c.Imp c) false false {⟨m, b⟩} 0 {⟨m, c⟩, ⟨m, c.Imp c⟩} ?_ ?_
    · exact .Plus_R_2 .Identity
    · refine .Imp_L c c false false {⟨m, c⟩} 0 {⟨m, c.Imp c⟩} ?_ ?_
      · exact .Identity
      · refine .Imp_L c c false false {⟨m, c⟩} 0 0 ?_ ?_
        · exact .Identity
        · exact .Identity

end ADJITest
