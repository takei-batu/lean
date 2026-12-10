import MathProject.ProofTheory.Adjoint.Basic_Multicut

/-!
# Admissibility of Multicut in ADJE
-/

open Formula Derivation
open scoped Multiset

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ Δ : Multiset (MFormula M)}

-- =============================================================================
-- 1. Base Case: `n = 0` (`weakening`)
-- =============================================================================

def weakening [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (hW : 𝖶 ∈ σ 𝒜.1) (hΔ : Δ = Multiset.replicate 0 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  simp only [Multiset.replicate_zero, zero_add] at hΔ
  subst hΔ
  have h_eq : (𝒟.getList : Multiset (MFormula M)) = Γ₁ := getList_eq 𝒟
  have h : ∀ x ∈ 𝒟.getList, 𝖶 ∈ σ x.1 := fun x hx =>
    σ.monotone (h_doi x (h_eq ▸ Multiset.mem_coe.mpr hx)) hW
  rw [← h_eq]
  exact Weakening' 𝒟.getList h ℰ

-- =============================================================================
-- 2. Case 1: Identity (`n + 1`)
-- =============================================================================

def 𝒟_identity
  (h_mu : n + 1 ∈ μ 𝒜.1) (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .id) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  subst hΔ
  match 𝒟 with
  | Identity => exact Contraction_n n h_mu ℰ

def ℰ_identity
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hE : ℰ.ruleKind = .id) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | Identity =>
    rw [Multiset.replicate_succ, Multiset.cons_add] at hΔ
    have ⟨h𝒞, h0⟩ := (Multiset.singleton_eq_cons_iff _).mp hΔ
    have hΓ₂ : Γ₂ = 0 := Multiset.eq_zero_of_subset_zero (h0 ▸ Multiset.subset_add_right)
    simpa [h𝒞, hΓ₂] using 𝒟

-- =============================================================================
-- 3. Case 2a: Left Commutative (`n + 1`, `𝒟` side)
-- =============================================================================

def 𝒟_commutative_struct
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .struct)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match 𝒟 with
  | .Weakening (𝒜 := φ) (Γ := Γ₁') hW 𝒟' => sorry
  | .Contraction (𝒜 := φ) (Γ := Γ₁') hC 𝒟' => sorry

def 𝒟_commutative_left [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .left)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match 𝒟 with
  | .Plus_L (m := m) (plus := _) (A := A) (B := B) (Γ := Γ₁') 𝒟₁ 𝒟₂ => sorry
  | .Zero_L (m := m) (zero := _) Γ₁' => sorry
  | .With_L_1 (m := m) (with_ := _) (A := A) (B := B) (Γ := Γ₁') 𝒟' => sorry
  | .With_L_2 (m := m) (with_ := _) (A := A) (B := B) (Γ := Γ₁') 𝒟' => sorry
  | .Tensor_L (m := m) (tensor := _) (A := A) (B := B) (Γ := Γ₁') 𝒟' => sorry
  | .One_L (m := m) (one := _) (Γ := Γ₁') 𝒟' => sorry
  | .Imp_L (m := m) (imp := _) (A := A) (B := B) Φ₁ Φ₂ h₁ 𝒟₁ 𝒟₂ => sorry
  | .Down_L (m := m) (l := l) (down := _) (h := h) (A := A) (Γ := Γ₁') 𝒟' => sorry
  | .Up_L (l := l) (m := m) (up := _) (h := h) (A := A) (Γ := Γ₁') h_side 𝒟' => sorry

-- =============================================================================
-- 4. Case 2b: Right Commutative (`n + 1`, `ℰ` side)
-- =============================================================================

def ℰ_commutative_right [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .right)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) ℰ' => sorry
  | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) ℰ' => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) ℰ₁ ℰ₂ => sorry
  | .Top_R (m := m) (top := _) Δ' => sorry
  | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ ℰ₁ ℰ₂ => sorry
  | .One_R (m := m) (one := _) => sorry
  | .Imp_R (m := m) (imp := _) (A := A) (B := B) ℰ' => sorry
  | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side ℰ' => sorry
  | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) ℰ' => sorry

def ℰ_commutative_struct [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .struct) (h_ncut : ¬ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Weakening (𝒜 := φ) (Γ := Δ') hW ℰ' => sorry
  | .Contraction (𝒜 := φ) (Γ := Δ') hC ℰ' => sorry

def ℰ_commutative_left [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_ncut : ¬ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Plus_L (m := m) (plus := _) (A := A) (B := B) (Γ := Δ') ℰ₁ ℰ₂ => sorry
  | .Zero_L (m := m) (zero := _) Δ' => sorry
  | .With_L_1 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ') ℰ' => sorry
  | .With_L_2 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ') ℰ' => sorry
  | .Tensor_L (m := m) (tensor := _) (A := A) (B := B) (Γ := Δ') ℰ' => sorry
  | .One_L (m := m) (one := _) (Γ := Δ') ℰ' => sorry
  | .Imp_L (m := m) (imp := _) (A := A) (B := B) Δ₁ Δ₂ h₁ ℰ₁ ℰ₂ =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_ncut
    have ⟨hΓ₂, hΔ₁₂⟩ := replicate_eq_cons_of_ne hΔ h_ncut
    obtain ⟨i, j, Φ₁, Φ₂, hij, hΔ₁, hΔ₂, hΓ_e⟩ := splitReplicate hΔ₁₂
    subst hΔ₁ hΔ₂
    match i, j with
    | 0, 0 => omega -- contradiction for hij : 0 + 0 = n + 1
    | 0, j + 1 =>
      simp only [Multiset.replicate_zero, zero_add] at h₁ ℰ₁ hij hΔ ih
      rw [hΓ₂, hΓ_e, Multiset.add_cons, add_left_comm]
      refine Imp_L (m := m) _ _ h₁ ℰ₁ ?_
      rw [← Multiset.add_cons]
      rw [← hij] at h_mu
      refine ih h_doi h_mk h_mu (Multiset.add_cons ..).symm 𝒟 ℰ₂ ?_
      cut_dec
    | i + 1, 0 => sorry
    | i + 1, j + 1 => sorry
  | .Down_L (m := m) (l := l) (down := _) (h := h) (A := A) (Γ := Δ') ℰ' => sorry
  | .Up_L (l := l) (m := m) (up := _) (h := h) (A := A) (Γ := Δ') h_side ℰ' => sorry

-- =============================================================================
-- 5. Case 3: Structural (`n + 1`, `Weakening` / `Contraction` on `𝒜` in `ℰ`)
-- =============================================================================

def structural
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_struct : ℰ.ruleKind = .struct) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match ℰ with
  | .Weakening (𝒜 := φ) (Γ := Δ') hW ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    rw [Multiset.replicate_succ, Multiset.cons_add] at hΔ
    have hΔ' : Δ' = Multiset.replicate n 𝒜 + Γ₂ := (Multiset.cons_inj_right 𝒜).mp hΔ
    have h_mu' : n ∈ μ 𝒜.1 := by simp [hW] at h_mu ⊢; grind
    exact ih h_doi h_mk h_mu' hΔ' 𝒟 ℰ' (by cut_dec)
  | .Contraction (𝒜 := φ) (Γ := Δ') hC ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    rw [Multiset.replicate_succ, Multiset.cons_add] at hΔ
    have hΔ' : Δ' = Multiset.replicate n 𝒜 + Γ₂ := (Multiset.cons_inj_right 𝒜).mp hΔ
    have hΔ'' : 𝒜 ::ₘ 𝒜 ::ₘ Δ' = Multiset.replicate (n + 2) 𝒜 + Γ₂ := by
      simp only [hΔ', Multiset.replicate_succ, Multiset.cons_add]
    have h_mu' : n + 2 ∈ μ 𝒜.1 := by rw [iff_two (by omega)]; exact hC
    exact ih h_doi h_mk h_mu' hΔ'' 𝒟 ℰ' (by cut_dec)

-- =============================================================================
-- 6. Case 4: Principal (`n + 1`, right rule in `𝒟` × left rule on `𝒜` in `ℰ`)
-- =============================================================================

/-- Principal cut cases (`𝒟` right rule × `ℰ` left rule on `𝒜`).
Case-splitting `ℰ` first and substituting `𝒜` from `h_cut` lets `cases 𝒟`
prune mismatched right rules by dependent typing alone (no `OpKind` needed). -/
def principal [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate (n + 1) 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  cases ℰ <;> try simp only [ruleKind, reduceCtorEq] at h_E
  all_goals
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut
    subst 𝒜
  all_goals cases 𝒟 <;> try simp only [ruleKind, reduceCtorEq] at h_D
  all_goals clear h_D h_E
  case Plus_L.Plus_R_1 => sorry
  case Plus_L.Plus_R_2 => sorry
  case With_L_1.With_R => sorry
  case With_L_2.With_R => sorry
  case Tensor_L.Tensor_R => sorry
  case One_L.One_R => sorry
  case Imp_L.Imp_R => sorry
  case Down_L.Down_R => sorry
  case Up_L.Up_R => sorry

-- =============================================================================
-- 7. Main Theorem: Admissibility of Multicut in ADJE (Theorem 3.1.1)
-- =============================================================================

def Multicut [DecidableEq M]
  {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ Δ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n ∈ μ 𝒜.1)
  (hΔ : Δ = Multiset.replicate n 𝒜 + Γ₂)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  match n with
  | 0 =>
    have hW : 𝖶 ∈ σ 𝒜.1 := by simpa using h_mu
    weakening h_doi hW hΔ 𝒟 ℰ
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
