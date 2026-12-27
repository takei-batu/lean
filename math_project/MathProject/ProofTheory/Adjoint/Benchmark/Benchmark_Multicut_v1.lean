import Lean.Elab.Command
import MathProject.ProofTheory.Adjoint.ADJE.MulticutDefs

/-!
# Admissibility of Multicut in ADJE (Benchmark v2)
-/

set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false

/-- Measure both heartbeats and elaboration time (ms) for a declaration. -/
local elab "#bench " cmd:command : command => do
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  try
    Lean.Elab.Command.elabCommand
      (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in $cmd))
  finally
    let hb := ((← IO.getNumHeartbeats) - hb0) / 1000
    let ms := (← IO.monoMsNow) - t0
    Lean.logInfo s!"heartbeats: {hb} | time: {ms} ms"

/-- Skip a benchmark declaration without commenting it out. -/
local elab "#skip " _cmd:command : command => pure ()

open ADJE
open Formula Derivation Multiset

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ Δ : Multiset (MFormula M)}

-- =============================================================================
-- 1. Case 1: Identity (`n + 1`)
-- =============================================================================

#bench
def 𝒟_identity
  (h_mu : n + 1 ∈ μ 𝒜.mode) (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .id) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  subst hΔ
  match 𝒟 with
  | Identity => exact Contraction_n n h_mu ℰ

#bench
def ℰ_identity
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hE : ℰ.ruleKind = .id) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | Identity =>
    rw [replicate_succ, cons_add] at hΔ
    have ⟨h𝒞, h0⟩ := (singleton_eq_cons_iff _).mp hΔ
    have hΓ₂ : Γ₂ = 0 := eq_zero_of_subset_zero (h0 ▸ subset_add_right)
    simpa [h𝒞, hΓ₂] using 𝒟

-- =============================================================================
-- 2. Case 2a: Left Commutative (`n + 1`, `𝒟` side)
-- =============================================================================

#bench
def 𝒟_commutative_struct
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .struct)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match 𝒟 with
  | .Weakening (𝒜 := φ) (Γ := Γ₁') hW 𝒟' =>
    rw[cons_add]
    refine .Weakening hW ?_
    have h_doi' : Γ₁' ≥ₘ 𝒜.mode := by grind
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .Contraction (𝒜 := φ) (Γ := Γ₁') hC 𝒟' =>
    rw[cons_add]
    refine .Contraction hC ?_
    simp only [← cons_add]
    have h_doi' : φ ::ₘ φ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)

#bench
def 𝒟_commutative_left [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .left)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match 𝒟 with
  | .Plus_L (m := l) (plus := _) (A := α) (B := β) (Γ := Γ₁') 𝒟₁ 𝒟₂ =>
    rw[cons_add]
    have : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..) -- need grind
    have h_doi' : ⟨l, α⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    have h_doi'' : ⟨l, β⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .Plus_L ?_ ?_
    all_goals rw[←cons_add]
    · exact ih h_doi' h_mk h_mu hΔ 𝒟₁ ℰ (by cut_dec)
    · exact ih h_doi'' h_mk h_mu hΔ 𝒟₂ ℰ (by cut_dec)
  | .Zero_L (m := l) (zero := _) Γ₁' =>
    let Γ₂' := ℰ.getList.diff (List.replicate (n + 1) 𝒜)
    have hΓ₂ : Γ₂' = Γ₂ := coe_diff_replicate (by rw [getList_eq, hΔ])
    rw [cons_add, ← hΓ₂, coe_add]
    exact Zero_L (m := l) (Γ₁' ++ Γ₂')
  | .With_L_1 (m := l) (with_ := _) (A := α) (B := β) (Γ := Γ₁') 𝒟' =>
    rw[cons_add]
    have : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..) -- need grind
    have h_doi' : ⟨l, α⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .With_L_1 ?_
    rw[←cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .With_L_2 (m := l) (with_ := _) (A := α) (B := β) (Γ := Γ₁') 𝒟' =>
    rw [cons_add]
    have : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..)
    have h_doi' : ⟨l, β⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .With_L_2 ?_
    rw [← cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .Tensor_L (m := l) (tensor := _) (A := α) (B := β) (Γ := Γ₁') 𝒟' =>
    rw [cons_add]
    have : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..)
    have h_doi' : ⟨l, α⟩ ::ₘ ⟨l, β⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .Tensor_L ?_
    rw [← cons_add, ← cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .One_L (m := l) (one := _) (Γ := Γ₁') 𝒟' =>
    rw [cons_add]
    have h_doi' : Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .One_L ?_
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .Imp_L (m := l) (imp := _) (A := α) (B := β) Φ₁ Φ₂ h₁ 𝒟₁ 𝒟₂ =>
    rw [cons_add, add_assoc]
    have : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..)
    have h_doi' : ⟨l, β⟩ ::ₘ Φ₂ ≥ₘ 𝒜.mode := by grind
    refine .Imp_L _ _ h₁ 𝒟₁ ?_
    rw [← cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟₂ ℰ (by cut_dec)
  | .Down_L (m := l) (l := r) (down := _) (h := h) (A := α) (Γ := Γ₁') 𝒟' =>
    rw [cons_add]
    have hl : l ≥ 𝒜.mode := h_doi _ (mem_cons_self ..)
    have : r ≥ 𝒜.mode := le_trans hl h
    have h_doi' : ⟨r, α⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    refine .Down_L ?_
    rw [← cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)
  | .Up_L (l := r) (m := l) (up := _) (h := h) (A := α) (Γ := Γ₁') h_side 𝒟' =>
    rw [cons_add]
    have h_doi' : ⟨r, α⟩ ::ₘ Γ₁' ≥ₘ 𝒜.mode := by grind
    have h_side' : r ≥ 𝒞.mode := le_trans h_mk h_side
    refine .Up_L h_side' ?_
    rw [← cons_add]
    exact ih h_doi' h_mk h_mu hΔ 𝒟' ℰ (by cut_dec)

-- =============================================================================
-- 3. Case 2b: Right Commutative (`n + 1`, `ℰ` side)
-- =============================================================================

#bench
def ℰ_commutative_right [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .right)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Plus_R_1 (m := k) (plus := _) (A := α) (B := β) ℰ' =>
    refine .Plus_R_1 ?_
    exact ih h_doi h_mk h_mu hΔ 𝒟 ℰ' (by cut_dec)
  | .Plus_R_2 (m := k) (plus := _) (A := α) (B := β) ℰ' =>
    refine .Plus_R_2 ?_
    exact ih h_doi h_mk h_mu hΔ 𝒟 ℰ' (by cut_dec)
  | .With_R (m := k) (with_ := _) (A := α) (B := β) ℰ₁ ℰ₂ =>
    refine .With_R ?_ ?_
    · exact ih h_doi h_mk h_mu hΔ 𝒟 ℰ₁ (by cut_dec)
    · exact ih h_doi h_mk h_mu hΔ 𝒟 ℰ₂ (by cut_dec)
  | .Top_R (m := k) (top := _) Δ' =>
    let Γ₂' := Δ'.diff (List.replicate (n + 1) 𝒜)
    have hΓ₂ : (Γ₂' : Multiset _) = Γ₂ := coe_diff_replicate hΔ
    rw [← getList_eq 𝒟, ← hΓ₂, coe_add]
    exact Top_R (m := k) (𝒟.getList ++ Γ₂')
  | .Tensor_R (m := k) (tensor := _) (A := α) (B := β) Δ₁ Δ₂ ℰ₁ ℰ₂ =>
    obtain ⟨i, j, Φ₁, Φ₂, hij, hΔ₁, hΔ₂, hΓ₂_eq⟩ := splitReplicate hΔ
    subst hΔ₁ hΔ₂
    match i, j with
    | 0, 0 => omega
    | 0, j + 1 =>
      simp only [replicate_zero, zero_add] at ℰ₁ hij ih
      rw [hΓ₂_eq, add_left_comm]
      refine Tensor_R (m := k) _ _ ℰ₁ ?_
      rw [← hij] at h_mu
      exact ih h_doi h_mk h_mu rfl 𝒟 ℰ₂ (by cut_dec)
    | i + 1, 0 =>
      simp only [replicate_zero, zero_add] at ℰ₂ ih
      rw [hΓ₂_eq, ← add_assoc]
      refine Tensor_R (m := k) _ _ ?_ ℰ₂
      rw [← hij] at h_mu
      exact ih h_doi h_mk h_mu rfl 𝒟 ℰ₁ (by cut_dec)
    | i + 1, j + 1 =>
      have hC : 𝖢 ∈ σ 𝒜.mode := (iff_two (n := n + 1) (by omega) 𝒜.mode).mp h_mu
      have cut_i : (Γ₁ + Φ₁) ⇒ ⟨k, α⟩ := by
        have h_mu_i : i + 1 ∈ μ 𝒜.mode := mu_of_ge_one (by omega) hC
        exact ih h_doi h_mk h_mu_i rfl 𝒟 ℰ₁ (by cut_dec)
      have cut_j : (Γ₁ + Φ₂) ⇒ ⟨k, β⟩ := by
        have h_mu_j : j + 1 ∈ μ 𝒜.mode := mu_of_ge_one (by omega) hC
        exact ih h_doi h_mk h_mu_j rfl 𝒟 ℰ₂ (by cut_dec)
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [hΓ₂_eq, add_add_add_comm]
      exact Tensor_R (m := k) _ _ cut_i cut_j
  | .One_R (m := k) (one := _) =>
    simp only [replicate_succ, cons_add, zero_ne_cons] at hΔ
  | .Imp_R (m := k) (imp := _) (A := α) (B := β) ℰ' =>
    refine .Imp_R ?_
    rw [← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
  | .Down_R (m := k) (l := l) (down := _) (h := h) (A := α) h_side ℰ' =>
    have h_mk' : 𝒜.mode ≥ l := h_side 𝒜 (by simp only [hΔ, replicate_succ, cons_add, mem_cons,
      mem_add, true_or])
    have h_side' : Γ₁ + Γ₂ ≥ₘ l := by grind
    refine .Down_R h_side' ?_
    exact ih h_doi h_mk' h_mu hΔ 𝒟 ℰ' (by cut_dec)
  | .Up_R (l := l) (m := k) (up := _) (h := h) (A := α) ℰ' =>
    have h_mk' : 𝒜.mode ≥ l := le_trans h h_mk
    refine .Up_R ?_
    exact ih h_doi h_mk' h_mu hΔ 𝒟 ℰ' (by cut_dec)

#bench
def ℰ_commutative_struct [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .struct) (h_ncut : ¬ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Weakening (𝒜 := φ) (Γ := Δ') hW ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Weakening hW ?_
    exact ih h_doi h_mk h_mu hΔ' 𝒟 ℰ' (by cut_dec)
  | .Contraction (𝒜 := φ) (Γ := Δ') hC ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Contraction hC ?_
    rw [← add_cons, ← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)

#bench
def ℰ_commutative_left [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_ncut : ¬ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Plus_L (m := l) (plus := _) (A := α) (B := β) (Γ := Δ') ℰ₁ ℰ₂ =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Plus_L ?_ ?_
    all_goals rw [← add_cons]
    · exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ₁ (by cut_dec)
    · exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ₂ (by cut_dec)
  | .Zero_L (m := l) (zero := _) Δ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    let Γ₂' := Δ'.diff (List.replicate (n + 1) 𝒜)
    have hΓe : Γ₂' = Γ₂.erase ⟨l, Formula.Zero⟩ := coe_diff_replicate hΔ'
    rw [hΓ₂, add_cons, ← getList_eq 𝒟, ← hΓe, coe_add]
    exact Zero_L (m := l) (𝒟.getList ++ Γ₂')
  | .With_L_1 (m := l) (with_ := _) (A := α) (B := β) (Γ := Δ') ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .With_L_1 ?_
    rw [← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)
  | .With_L_2 (m := l) (with_ := _) (A := α) (B := β) (Γ := Δ') ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .With_L_2 ?_
    rw [← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)
  | .Tensor_L (m := l) (tensor := _) (A := α) (B := β) (Γ := Δ') ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Tensor_L ?_
    rw [← add_cons, ← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)
  | .One_L (m := l) (one := _) (Γ := Δ') ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .One_L ?_
    exact ih h_doi h_mk h_mu hΔ' 𝒟 ℰ' (by cut_dec)
  | .Imp_L (m := l) (imp := _) (A := α) (B := β) Δ₁ Δ₂ side ℰ₁ ℰ₂ =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ₁₂⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    obtain ⟨i, j, Φ₁, Φ₂, hij, hΔ₁, hΔ₂, hΓ₂_eq⟩ := splitReplicate hΔ₁₂
    subst hΔ₁ hΔ₂
    match i, j with
    | 0, 0 => omega -- contradiction for hij : 0 + 0 = n + 1
    | 0, j + 1 =>
      simp only [replicate_zero, zero_add] at side ℰ₁ hij ih
      rw [hΓ₂, hΓ₂_eq, add_cons, add_left_comm]
      refine Imp_L (m := l) _ _ side ℰ₁ ?_
      rw [← add_cons]
      rw [← hij] at h_mu
      exact ih h_doi h_mk h_mu (add_cons ..).symm 𝒟 ℰ₂ (by cut_dec)
    | i + 1, 0 =>
      simp only [replicate_zero, zero_add] at ℰ₂ ih
      rw [hΓ₂, hΓ₂_eq, add_cons, ← add_assoc]
      have h_𝒜l : 𝒜.mode ≥ l := side 𝒜 (by simp)
      have side' : Γ₁ + Φ₁ ≥ₘ l := by grind
      refine Imp_L (m := l) _ _ side' ?_ ℰ₂
      rw [← hij] at h_mu
      exact ih h_doi h_𝒜l h_mu rfl 𝒟 ℰ₁ (by cut_dec)
    | i + 1, j + 1 =>
      have hC : 𝖢 ∈ σ 𝒜.mode := (iff_two (n := n + 1) (by omega) 𝒜.mode).mp h_mu
      have h_𝒜l : 𝒜.mode ≥ l := side 𝒜 (by simp)
      have side' : Γ₁ + Φ₁ ≥ₘ l := by grind
      have cut_i : (Γ₁ + Φ₁) ⇒ ⟨l, α⟩ := by
        have h_mu_i : i + 1 ∈ μ 𝒜.mode := mu_of_ge_one (by omega) hC
        exact ih h_doi h_𝒜l h_mu_i rfl 𝒟 ℰ₁ (by cut_dec)
      have cut_j : (⟨l, β⟩ ::ₘ (Γ₁ + Φ₂)) ⇒ 𝒞 := by
        have h_mu_j : j + 1 ∈ μ 𝒜.mode := mu_of_ge_one (by omega) hC
        rw [← add_cons]
        exact ih h_doi h_mk h_mu_j (add_cons ..).symm 𝒟 ℰ₂ (by cut_dec)
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [hΓ₂, hΓ₂_eq, add_cons, add_add_add_comm]
      exact Imp_L (m := l) _ _ side' cut_i cut_j
  | .Down_L (m := l) (l := r) (down := _) (h := h) (A := α) (Γ := Δ') ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Down_L ?_
    rw [← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)
  | .Up_L (l := r) (m := l) (up := _) (h := h) (A := α) (Γ := Δ') h_side ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ'⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    rw [hΓ₂, add_cons]
    refine .Up_L h_side ?_
    rw [← add_cons]
    exact ih h_doi h_mk h_mu (by simp only [hΔ', add_cons]) 𝒟 ℰ' (by cut_dec)

-- =============================================================================
-- 4. Case 3: Structural (`n + 1`, `Weakening` / `Contraction` on `𝒜` in `ℰ`)
-- =============================================================================

#bench
def structural
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_struct : ℰ.ruleKind = .struct) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Weakening (𝒜 := φ) (Γ := Δ') hW ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    rw [replicate_succ, cons_add, cons_inj_right 𝒜] at hΔ
    have h_mu' : n ∈ μ 𝒜.mode := by simp [hW] at h_mu ⊢; grind
    exact ih h_doi h_mk h_mu' hΔ 𝒟 ℰ' (by cut_dec)
  | .Contraction (𝒜 := φ) (Γ := Δ') hC ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    rw [←cons_inj_right 𝒜, ←cons_add, ←replicate_succ] at hΔ
    have h_mu' : n + 2 ∈ μ 𝒜.mode := by rw [iff_two (by omega)]; exact hC
    exact ih h_doi h_mk h_mu' hΔ 𝒟 ℰ' (by cut_dec)

-- =============================================================================
-- 5. Case 4: Principal (`n + 1`, right rule in `𝒟` × left rule on `𝒜` in `ℰ`)
-- =============================================================================

#bench
/-- Principal cut cases for a single cut formula (`n = 1`, `Δ = 𝒜 ::ₘ Γ₂`). -/
def principal_one
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode)
  (hΔ : Δ = 𝒜 ::ₘ Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  cases ℰ <;> try simp only [ruleKind, reduceCtorEq] at h_E
  all_goals
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut
    subst 𝒜
    dsimp only at h_doi h_mk
    cases 𝒟 <;>
    (try simp only [ruleKind, reduceCtorEq] at h_D) <;>
    (clear h_D h_E; rw [cons_inj_right] at hΔ; subst Γ₂)
  case Plus_L.Plus_R_1 m _ A B Δ' ℰ₁ ℰ₂ _ 𝒟' =>
    exact ih h_doi h_mk mu_one rfl 𝒟' ℰ₁ (by cut_dec)
  case Plus_L.Plus_R_2 m _ A B Δ' ℰ₁ ℰ₂ _ 𝒟' =>
    exact ih h_doi h_mk mu_one rfl 𝒟' ℰ₂ (by cut_dec)
  case With_L_1.With_R m _ A B Δ' ℰ' _ 𝒟₁ 𝒟₂ =>
    exact ih h_doi h_mk mu_one rfl 𝒟₁ ℰ' (by cut_dec)
  case With_L_2.With_R m _ A B Δ' ℰ' _ 𝒟₁ 𝒟₂ =>
    exact ih h_doi h_mk mu_one rfl 𝒟₂ ℰ' (by cut_dec)
  case Tensor_L.Tensor_R m _ A B Δ' ℰ' Φ₁ Φ₂ _ 𝒟₁ 𝒟₂ =>
    have side₁ : Φ₁ ≥ₘ m := by grind
    have side₂ : Φ₂ ≥ₘ m := by grind
    have cutA : ⟨m, B⟩ ::ₘ (Φ₁ + Δ') ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih side₁ h_mk mu_one rfl 𝒟₁ ℰ' (by cut_dec)
    rw [add_comm Φ₁, add_assoc]
    exact ih side₂ h_mk mu_one rfl 𝒟₂ cutA (by cut_dec)
  case One_L.One_R m _ Δ' ℰ' _ =>
    rw [zero_add]
    exact ℰ'
  case Imp_L.Imp_R m _ A B Δ₁ Δ₂ side ℰ₁ ℰ₂ _ 𝒟' =>
    have side₀ : Δ₁ + Γ₁ ≥ₘ m := by grind
    have cutA : Δ₁ + Γ₁ ⇒ ⟨m, B⟩ :=
      ih side (le_refl m) mu_one rfl ℰ₁ 𝒟' (by cut_dec)
    rw [add_left_comm, ← add_assoc]
    exact ih side₀ h_mk mu_one rfl cutA ℰ₂ (by cut_dec)
  case Down_L.Down_R m l _ h A Δ' ℰ' _ side _ 𝒟' =>
    have h_mk' : l ≥ 𝒞.mode := le_trans h_mk h
    exact ih side h_mk' mu_one rfl 𝒟' ℰ' (by cut_dec)
  case Up_L.Up_R l m _ h A Δ' side ℰ' _ _ 𝒟' =>
    have h_doi' : Γ₁ ≥ₘ l := fun x hx => le_trans h (h_doi x hx)
    exact ih h_doi' side mu_one rfl 𝒟' ℰ' (by cut_dec)

#bench
/-- Principal cut cases for multiple cut formulas
(`n + 2` copies, requiring Contraction `𝖢 ∈ σ 𝒜.mode`). -/
def principal_contraction [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 2 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 2) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  have hC : 𝖢 ∈ σ 𝒜.mode := (iff_two (n := n + 2) (by omega) 𝒜.mode).mp h_mu
  have h_mu' : n + 1 ∈ μ 𝒜.mode := mu_of_ge_one (by omega) hC
  cases ℰ <;> try simp only [ruleKind, reduceCtorEq] at h_E
  all_goals
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut
    subst 𝒜
    dsimp only at h_doi h_mk hC h_mu'
    cases 𝒟 <;> (try simp only [ruleKind, reduceCtorEq] at h_D) <;>
      (clear h_D h_E; rw [replicate_succ, cons_add, cons_inj_right] at hΔ)
  case Plus_L.Plus_R_1 m _ A B Δ' ℰ₁ ℰ₂ _ 𝒟' =>
    let 𝒟 : Γ₁ ⇒ ⟨m, A.Plus B⟩ := 𝒟'.Plus_R_1
    have cut_n : ⟨m, A⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ₁ (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih h_doi h_mk mu_one rfl 𝒟' cut_n (by cut_dec)
  case Plus_L.Plus_R_2 m _ A B Δ' ℰ₁ ℰ₂ _ 𝒟' =>
    let 𝒟 : Γ₁ ⇒ ⟨m, A.Plus B⟩ := 𝒟'.Plus_R_2
    have cut_n : ⟨m, B⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ₂ (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih h_doi h_mk mu_one rfl 𝒟' cut_n (by cut_dec)
  case With_L_1.With_R m _ A B Δ' ℰ' _ 𝒟₁ 𝒟₂ =>
    let 𝒟 := 𝒟₁.With_R 𝒟₂
    have cut_n : ⟨m, A⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih h_doi h_mk mu_one rfl 𝒟₁ cut_n (by cut_dec)
  case With_L_2.With_R m _ A B Δ' ℰ' _ 𝒟₁ 𝒟₂ =>
    let 𝒟 := 𝒟₁.With_R 𝒟₂
    have cut_n : ⟨m, B⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih h_doi h_mk mu_one rfl 𝒟₂ cut_n (by cut_dec)
  case Tensor_L.Tensor_R m _ A B Δ' ℰ' Φ₁ Φ₂ _ 𝒟₁ 𝒟₂ =>
    let 𝒟 := Tensor_R Φ₁ Φ₂ 𝒟₁ 𝒟₂
    have side₁ : Φ₁ ≥ₘ m := by grind
    have side₂ : Φ₂ ≥ₘ m := by grind
    have cut_n : ⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ (Φ₁ + Φ₂ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons, ← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
    have cutA : ⟨m, B⟩ ::ₘ (Φ₁ + (Φ₁ + Φ₂ + Γ₂)) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih side₁ h_mk mu_one rfl 𝒟₁ cut_n (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [show (Φ₁ + Φ₂) + (Φ₁ + Φ₂) + Γ₂ = Φ₂ + (Φ₁ + (Φ₁ + Φ₂ + Γ₂)) by ac_rfl]
    exact ih side₂ h_mk mu_one rfl 𝒟₂ cutA (by cut_dec)
  case One_L.One_R m _ Δ' ℰ' _ =>
    let 𝒟 : 0 ⇒ ⟨m, Formula.One⟩ := One_R
    exact ih h_doi h_mk h_mu' hΔ 𝒟 ℰ' (by cut_dec)
  case Imp_L.Imp_R m _ A B Δ₁ Δ₂ side ℰ₁ ℰ₂ _ 𝒟' =>
    obtain ⟨i, j, Φ₁, Φ₂, hij, hΔ₁, hΔ₂, hΓ₂_eq⟩ := splitReplicate hΔ
    subst hΔ₁ hΔ₂
    let 𝒟 := 𝒟'.Imp_R
    have side₀ : Φ₁ + Γ₁ ≥ₘ m := by grind
    have side₁ : Γ₁ + Φ₁ ≥ₘ m := by grind
    have side₂ : (Γ₁ + Φ₁) + Γ₁ ≥ₘ m := by grind
    match i, j with
    | 0, 0 => omega
    | 0, j + 1 =>
      simp only [replicate_zero, zero_add] at side ℰ₁ ih
      have cut_j : (⟨m, B⟩ ::ₘ (Γ₁ + Φ₂)) ⇒ 𝒞 := by
        have h_mu_j : j + 1 ∈ μ m := mu_of_ge_one (by omega) hC
        rw [← add_cons]
        exact ih h_doi h_mk h_mu_j (add_cons ..).symm 𝒟 ℰ₂ (by cut_dec)
      have cutA : (Φ₁ + Γ₁) ⇒ ⟨m, B⟩ :=
        ih side (le_refl m) mu_one rfl ℰ₁ 𝒟' (by cut_dec)
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [hΓ₂_eq, show (Γ₁ + Γ₁) + (Φ₁ + Φ₂) = (Φ₁ + Γ₁) + (Γ₁ + Φ₂) by ac_rfl]
      exact ih side₀ h_mk mu_one rfl cutA cut_j (by cut_dec)
    | i + 1, 0 =>
      simp only [replicate_zero, zero_add] at ℰ₂ ih
      have cut_i : (Γ₁ + Φ₁) ⇒ ⟨m, A⟩ := by
        have h_mu_i : i + 1 ∈ μ m := mu_of_ge_one (by omega) hC
        exact ih h_doi (le_refl m) h_mu_i rfl 𝒟 ℰ₁ (by cut_dec)
      have cutA : ((Γ₁ + Φ₁) + Γ₁) ⇒ ⟨m, B⟩ :=
        ih side₁ (le_refl m) mu_one rfl cut_i 𝒟' (by cut_dec)
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [hΓ₂_eq, show (Γ₁ + Γ₁) + (Φ₁ + Φ₂) = ((Γ₁ + Φ₁) + Γ₁) + Φ₂ by ac_rfl]
      exact ih side₂ h_mk mu_one rfl cutA ℰ₂ (by cut_dec)
    | i + 1, j + 1 =>
      have cut_i : (Γ₁ + Φ₁) ⇒ ⟨m, A⟩ := by
        have h_mu_i : i + 1 ∈ μ m := mu_of_ge_one (by omega) hC
        exact ih h_doi (le_refl m) h_mu_i rfl 𝒟 ℰ₁ (by cut_dec)
      have cut_j : (⟨m, B⟩ ::ₘ (Γ₁ + Φ₂)) ⇒ 𝒞 := by
        have h_mu_j : j + 1 ∈ μ m := mu_of_ge_one (by omega) hC
        rw [← add_cons]
        exact ih h_doi h_mk h_mu_j (add_cons ..).symm 𝒟 ℰ₂ (by cut_dec)
      have cutA : ((Γ₁ + Φ₁) + Γ₁) ⇒ ⟨m, B⟩ :=
        ih side₁ (le_refl m) mu_one rfl cut_i 𝒟' (by cut_dec)
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [add_assoc]
      refine Contraction_antecedent h_doi hC 𝒟 ?_
      rw [hΓ₂_eq, show (Γ₁ + Γ₁) + (Γ₁ + (Φ₁ + Φ₂)) = ((Γ₁ + Φ₁) + Γ₁) + (Γ₁ + Φ₂) by ac_rfl]
      exact ih side₂ h_mk mu_one rfl cutA cut_j (by cut_dec)
  case Down_L.Down_R m l _ h A Δ' ℰ' _ side _ 𝒟' =>
    let 𝒟 : Γ₁ ⇒ ⟨m, Down h A⟩ := Down_R side 𝒟'
    have h_mk' : l ≥ 𝒞.mode := le_trans h_mk h
    have cut_n : ⟨l, A⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih side h_mk' mu_one rfl 𝒟' cut_n (by cut_dec)
  case Up_L.Up_R l m _ h A Δ' side ℰ' _ _ 𝒟' =>
    let 𝒟 : Γ₁ ⇒ ⟨m, Up h A⟩ := Up_R 𝒟'
    have h_doi' : Γ₁ ≥ₘ l := fun x hx => le_trans h (h_doi x hx)
    have cut_n : ⟨l, A⟩ ::ₘ (Γ₁ + Γ₂) ⇒ 𝒞 := by
      rw [← add_cons]
      exact ih h_doi h_mk h_mu' (by simp only [hΔ, add_cons]) 𝒟 ℰ' (by cut_dec)
    refine Contraction_antecedent h_doi hC 𝒟 ?_
    rw [add_assoc]
    exact ih h_doi' side mu_one rfl 𝒟' cut_n (by cut_dec)

#bench
/-- Principal cut cases (`𝒟` right rule × `ℰ` left rule on `𝒜`),
dispatching `n = 0` (`principal_one`) vs `n + 1` (`principal_contraction`). -/
def principal [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n + 1 ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  match n with
  | 0 => principal_one h_doi h_mk hΔ 𝒟 ℰ h_D h_E h_cut ih
  | _ + 1 => principal_contraction h_doi h_mk h_mu hΔ 𝒟 ℰ h_D h_E h_cut ih

-- =============================================================================
-- 6. Main Theorem: Admissibility of Multicut in ADJE (Theorem 3.1.1)
-- =============================================================================

#bench
def Multicut [DecidableEq M]
  {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ Δ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) (h_mu : n ∈ μ 𝒜.mode)
  (hΔ : Δ = replicate n 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  match n with
  | 0 => by
    have hW : 𝖶 ∈ σ 𝒜.mode := by simpa using h_mu
    simp only [replicate_zero, zero_add] at hΔ
    subst hΔ
    exact Weakening_antecedent h_doi hW 𝒟 ℰ
  | n + 1 =>
    have ih : CutIH 𝒟 ℰ := fun h_doi' h_mk' h_mu' hΔ' 𝒟' ℰ' h_dec =>
      Multicut h_doi' h_mk' h_mu' hΔ' 𝒟' ℰ'
    match hD : 𝒟.ruleKind, hE : ℰ.ruleKind with
    | .id, _ => 𝒟_identity h_mu hΔ 𝒟 ℰ hD
    | _, .id => ℰ_identity hΔ 𝒟 ℰ hE
    | .left, _ => 𝒟_commutative_left h_doi h_mk h_mu hΔ 𝒟 ℰ hD ih
    | .struct, _ => 𝒟_commutative_struct h_doi h_mk h_mu hΔ 𝒟 ℰ hD ih
    | _, .right => ℰ_commutative_right h_doi h_mk h_mu hΔ 𝒟 ℰ hE ih
    | _, .struct =>
      if hAct : ℰ.actsOnCut 𝒜 then
        structural h_doi h_mk h_mu hΔ 𝒟 ℰ hE hAct ih
      else
        ℰ_commutative_struct h_doi h_mk h_mu hΔ 𝒟 ℰ hE hAct ih
    | .right, .left =>
      if hAct : ℰ.actsOnCut 𝒜 then
        principal h_doi h_mk h_mu hΔ 𝒟 ℰ hD hE hAct ih
      else
        ℰ_commutative_left h_doi h_mk h_mu hΔ 𝒟 ℰ hE hAct ih
termination_by (𝒜, (⟨Γ₁, 𝒜, 𝒟⟩ : MDerivation M), (⟨Δ, 𝒞, ℰ⟩ : MDerivation M))
decreasing_by exact h_dec
