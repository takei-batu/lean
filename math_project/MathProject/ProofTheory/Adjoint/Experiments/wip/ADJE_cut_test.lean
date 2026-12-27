import MathProject.ProofTheory.Adjoint.ADJE
import MathProject.ProofTheory.Adjoint.Split

/-! Admissible for Multicut and Cut Elimination-/

open List Formula ADJE Derivation

variable {M : Type} [Preorder M]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
/-- Admissible for Multicut -/
def Multicut [perm : PermList (Γ₁ ++ Γ₂) Γ] [HasSigma M]
  {m k : M} {φ : Formula m} {C : Formula k}
  (n : Nat) (side₁ : Γ₁ ≥ₘ m) (side₂ : m ≥ k) (h : n ∈ μ m)
  (𝒟 : Derivation Γ₁ φ) (ℰ : Derivation (cons_n n ⟨m, φ⟩ Γ₂) C) : Derivation Γ C := by
  generalize ctx : (cons_n n ⟨m, φ⟩ Γ₂) = Δ at ℰ
  match h_n : n, h𝒟 : 𝒟, hℰ : ℰ with
  -- # Identity ケース
  | 1, .Id, _ =>
    simp only [cons_n] at ctx
    subst_vars
    exact Exchange ℰ
  | n + 2, .Id, _ =>
    subst_vars
    rw [iff_two (by omega)] at h
    have ℰ' := Contraction_n (n+1) h ℰ
    exact Exchange ℰ'
  | 1, _, .Id =>
    subst_vars
    simp only [cons_n] at ctx
    injection ctx with head_eq _
    injection head_eq
    subst_vars
    simp only [append_nil] at perm
    exact Exchange 𝒟
  | n + 2, _, .Id =>
    subst_vars
    simp only [cons_n] at ctx
    injection ctx with _ tail_eq
    contradiction

  -- # Commutative cases with n = 0 i.e. Weakening'
  | 0, 𝒟, ℰ =>
    simp only [cons_n] at ctx
    subst_vars
    rw [iff_zero] at h
    have hW : ∀ x ∈ Γ₁, 𝒲 ∈ σ x.1 := fun x hx => (σ.monotone (side₁ x hx)) h
    have ℰ' := Weakening' hW ℰ
    exact Exchange ℰ'

  -- # Commutative cases with n ≥ 1 i.e. Contraction' for ℰ
  | n+1, _, Zero_L (ext := .there ext) =>
    sorry
  | n+1, _, Plus_L (ext := .there ext) (A := α) (B := β) ℰ₁ ℰ₂ =>
    sorry
  | n+1, _, Plus_R_1 (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, Plus_R_2 (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, Top_R =>
    sorry
  | n+1, _, Tensor_L (ext := .there ext) (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, Tensor_R (perm := perm') (A := α) (B := β) ℰ₁ ℰ₂ =>
    sorry
  | n+1, _, One_L (ext := .there ext) ℰ₁ =>
    sorry
  | n+1, _, With_L_1 (ext := .there ext) (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, With_L_2 (ext := .there ext) (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, With_R (A := α) (B := β) ℰ₁ ℰ₂ =>
    sorry
  | n+1, _,
    Imp_L (m := l) (Γ₁ := Φ₁) (Γ₂ := Φ₂) (ext := .there ext) (perm := perm') (A := α) (B := β) side' ℰ₁ ℰ₂ =>
    subst_vars
    rcases extract_there_cons_n_split ctx ext with _ | ⟨ext_tail⟩
    · exact Multicut (_ + 2) side₁ side₂ h 𝒟 (Imp_L (ext := .head) (perm := perm') side' ℰ₁ ℰ₂)
    · have ⟨i, j, eq', Φ₁', Φ₂', perm'', perm₁, perm₂⟩ := perm_cons_n_split ⟨m, φ⟩ (n + 1) perm'
      sorry
  | n+1, _, Imp_R (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, _, Up_L (ext := .there ext) (A := α) side' ℰ₁ =>
    sorry
  | n+1, _, Up_R (A := α) ℰ₁ =>
    sorry
  | n+1, _, Down_L (ext := .there ext) (A := α) ℰ₁ =>
    sorry
  | n+1, _, Down_R (A := α) side' ℰ₁ =>
    sorry

  -- # Commutative cases with n ≥ 1 i.e. Contraction' for 𝒟
  | n+1, Weakening (Γ := Φ₂) h𝒲 𝒟₁, _ =>
    sorry
  | n+1, Contraction h𝒞 𝒟₁, _ =>
    sorry
  | n+1, Plus_L (m := l) (A := α) (B := β) 𝒟₁ 𝒟₂, _ =>
    sorry
  | n+1, Zero_L, _ =>
    sorry
  | n+1, With_L_1 (m := l) (A := α) (B := β) 𝒟₁, _ =>
    sorry
  | n+1, With_L_2 (m := l) (A := α) (B := β) 𝒟₁, _ =>
    sorry
  | n+1, Tensor_L (m := l) (A := α) (B := β) 𝒟₁, _ =>
    sorry
  | n+1, One_L 𝒟₁, _ =>
    sorry
  | n+1, Imp_L (m := l) (perm := perm') (A := α) (B := β) side' 𝒟₁ 𝒟₂, _ =>
    sorry
  | n+1, Up_L (m := l) (A := α) side' 𝒟₁, _ =>
    sorry
  | n+1, Down_L (m := l) (A := α) 𝒟₁, _ =>
    sorry

  -- # Structural cases
  | 1, _, Weakening (Γ := Φ₂) (C := C) h𝒲 ℰ₁ =>
    simp only [cons_n] at ctx
    injection ctx with head_eq
    injection head_eq
    subst_vars
    rw [←iff_zero] at h𝒲
    have cut : Derivation (Γ₁ ++ Φ₂) C := Multicut 0 side₁ side₂ h𝒲 𝒟 ℰ₁
    exact Exchange cut
  | n + 2, _, Weakening (C := C) h𝒲 ℰ₁ =>
    simp only [cons_n] at ctx
    injection ctx
    subst_vars
    have h' := mu_more_than_two (by omega) m h
    have cut : Derivation (Γ₁ ++ Γ₂) C := Multicut (n+1) side₁ side₂ h' 𝒟 ℰ₁
    exact Exchange cut
  | n+1, _, Contraction (C := C) h𝒞 ℰ₁ =>
    simp only [cons_n] at ctx
    injection ctx with head_eq
    obtain ⟨rfl, rfl⟩ := head_eq
    subst_vars
    have h' := (iff_two (n := n+2) (by omega) m).mpr h𝒞
    have cut : Derivation (Γ₁ ++ Γ₂) C := Multicut (n+2) side₁ side₂ h' 𝒟 ℰ₁
    exact Exchange cut

  -- # Principal cases
  -- ## Imp case
  | n+1, Imp_R 𝒟₁,
    Imp_L (m := m) (Γ₁ := Φ₁) (Γ₂ := Φ₂) (ext := .head) (perm := perm') (A := α) (B := β) side' ℰ₁ ℰ₂ =>
    simp only [cons_n] at ctx
    injection ctx with head_eq tail_eq
    injection head_eq with m_eq eq
    subst m_eq
    have ⟨hA, hB⟩ := Imp_eq.mp (eq_of_heq eq)
    rw[←tail_eq] at perm'
    subst_vars
    have 𝒟 := Imp_R 𝒟₁
    have ⟨i, j, eq', Φ₁', Φ₂', perm'', perm₁, perm₂⟩ := perm_cons_n_split ⟨m, Imp α β⟩ n perm'
    rw[←DoI_of_permList (perm := perm₁)] at side'
    have ℰ₁' := Exchange (perm := perm₁.symm) ℰ₁
    have : PermList (⟨m, β⟩ :: cons_n j ⟨m, α.Imp β⟩ Φ₂') (⟨m, β⟩ :: Φ₂) := inferInstance
    have ℰ₂' := Exchange (perm := this.symm) ℰ₂
    match i, j with
    | 0, 0 =>
      simp only [cons_n] at side' perm₁ ℰ₁' perm₂ ℰ₂'
      have perm₃ : PermList (Φ₁' ++ (Γ₁ ++ Φ₂')) (Γ₁ ++ (Φ₁' ++ Φ₂')) := inferInstance
      have perm₄ : PermList (Γ₁ ++ (Φ₁' ++ Φ₂')) (Γ₁ ++ Γ₂) := inferInstance
      have cut₁ : Derivation (Φ₁' ++ Γ₁) β := Multicut 1 side' le_rfl mu_one ℰ₁' 𝒟₁
      have cut₂ : Derivation (Φ₁' ++ (Γ₁ ++ Φ₂')) C := Multicut 1 (DoI.append.mpr ⟨side', side₁⟩) side₂ mu_one cut₁ ℰ₂'
      have := Exchange (perm := perm₃) cut₂
      exact Exchange (perm := perm₄.trans perm) this
    | i+1, 0 =>
      simp only [Nat.add_zero] at eq'
      simp only [cons_n] at perm₂ ℰ₂'
      have hi := eq' ▸ mu_more_than_two (by omega) m h
      have hΓ₁ := contraction_of_mu (by omega) h side₁
      have perm₃ : PermList (Γ₁ ++ Φ₁' ++ (Γ₁ ++ Φ₂')) (Γ₁ ++ Γ₁ ++ (Φ₁' ++ Φ₂')) := inferInstance
      have perm₄ : PermList (Γ₁ ++ (Φ₁' ++ Φ₂')) (Γ₁ ++ Γ₂) := inferInstance
      have cut₁ : Derivation (Γ₁ ++ Φ₁') α := Multicut (i + 1) side₁ le_rfl hi 𝒟 ℰ₁'
      have cut₂ : Derivation (⟨m,α⟩ :: Γ₁ ++ Φ₂') C := Multicut 1 (by grind) side₂ mu_one 𝒟₁ ℰ₂'
      have cut₃ : Derivation (Γ₁ ++ Φ₁' ++ (Γ₁ ++ Φ₂')) C := Multicut 1 (DoI.append.mpr ⟨side₁, DoI.cons_n side'⟩) side₂ mu_one cut₁ cut₂
      have := Exchange (perm := perm₃) cut₃
      have cut₄ := Contraction' hΓ₁ this
      exact Exchange (perm := perm₄.trans perm) cut₄
    | 0, j+1 =>
      simp only [Nat.zero_add] at eq'
      simp only [cons_n] at perm₁ ℰ₁'
      have hj := eq' ▸ mu_more_than_two (by omega) m h
      have hΓ₁ := contraction_of_mu (by omega) h side₁
      have perm₂' : PermList (cons_n (j + 1) ⟨m, α.Imp β⟩ (⟨m, β⟩ :: Φ₂')) (⟨m, β⟩ :: (cons_n (j + 1) ⟨m, α.Imp β⟩ Φ₂')) := inferInstance
      have ℰ₂'' := Exchange (perm := perm₂'.symm) ℰ₂'
      have perm₃ : PermList (Φ₁' ++ Γ₁ ++ (Γ₁ ++ Φ₂')) (Γ₁ ++ Γ₁ ++ (Φ₁' ++ Φ₂')) := inferInstance
      have perm₄: PermList (Γ₁ ++ (Φ₁' ++ Φ₂')) (Γ₁ ++ Γ₂) := inferInstance
      have cut₁ : Derivation (Γ₁ ++ (⟨m, β⟩ :: Φ₂')) C := Multicut (j + 1) side₁ side₂ hj 𝒟 ℰ₂''
      have cut₂ : Derivation (Φ₁' ++ Γ₁) β := Multicut 1 side' le_rfl mu_one ℰ₁' 𝒟₁
      have : PermList (Γ₁ ++ ⟨m, β⟩ :: Φ₂') (⟨m, β⟩ :: Γ₁ ++ Φ₂') := inferInstance
      have := Exchange (perm := this) cut₁
      have cut₃ : Derivation (Φ₁' ++ Γ₁ ++ (Γ₁ ++ Φ₂')) C :=
        Multicut 1 (DoI.append.mpr ⟨side', side₁⟩) side₂ mu_one cut₂ this
      have := Exchange (perm := perm₃) cut₃
      have cut₄ := Contraction' hΓ₁ this
      exact Exchange (perm := perm₄.trans perm) cut₄
    | i+1, j+1 => sorry

  -- ## Plus cases
  | n+1, Plus_R_1 𝒟₁, Plus_L (ext := .head) (A := α) (B := β) ℰ₁ ℰ₂ =>
    sorry
  | n+1, Plus_R_2 𝒟₁, Plus_L (ext := .head) (A := α) (B := β) ℰ₁ ℰ₂ =>
    sorry

  -- ## With cases
  | n+1, With_R 𝒟₁ 𝒟₂, With_L_1 (ext := .head) (A := α) (B := β) ℰ₁ =>
    sorry
  | n+1, With_R 𝒟₁ 𝒟₂, With_L_2 (ext := .head) (A := α) (B := β) ℰ₁ =>
    sorry

  -- ## Tensor case
  | n+1, Tensor_R 𝒟₁ 𝒟₂, Tensor_L (ext := .head) (A := α) (B := β) ℰ₁ =>
    sorry

  -- ## One case
  | n+1, One_R, One_L (ext := .head) ℰ₁ =>
    sorry

  -- ## Up case
  | n+1, Up_R 𝒟₁, Up_L (ext := .head) (A := α) side' ℰ₁ =>
    sorry

  -- ## Down case
  | n+1, Down_R side' 𝒟₁, Down_L (ext := .head) (A := α) ℰ₁ =>
    sorry

  -- # Contradiction cases (cross-connective mismatch)
  | n+1, _, One_R =>
    contradiction
  -- Plus_L (.head) mismatches
  | n+1, Top_R,        Plus_L (ext := .head) _ _
  | n+1, Tensor_R _ _, Plus_L (ext := .head) _ _
  | n+1, One_R,        Plus_L (ext := .head) _ _
  | n+1, With_R _ _,   Plus_L (ext := .head) _ _
  | n+1, Imp_R _,      Plus_L (ext := .head) _ _
  | n+1, Up_R _,       Plus_L (ext := .head) _ _
  | n+1, Down_R _ _,   Plus_L (ext := .head) _ _
  -- Zero_L (.head) mismatches (no Zero_R exists, so all 9 R-rules mismatch)
  | n+1, Plus_R_1 _,   Zero_L (ext := .head)
  | n+1, Plus_R_2 _,   Zero_L (ext := .head)
  | n+1, Top_R,        Zero_L (ext := .head)
  | n+1, Tensor_R _ _, Zero_L (ext := .head)
  | n+1, One_R,        Zero_L (ext := .head)
  | n+1, With_R _ _,   Zero_L (ext := .head)
  | n+1, Imp_R _,      Zero_L (ext := .head)
  | n+1, Up_R _,       Zero_L (ext := .head)
  | n+1, Down_R _ _,   Zero_L (ext := .head)
  -- With_L_1 (.head) mismatches
  | n+1, Plus_R_1 _,   With_L_1 (ext := .head) _
  | n+1, Plus_R_2 _,   With_L_1 (ext := .head) _
  | n+1, Top_R,        With_L_1 (ext := .head) _
  | n+1, Tensor_R _ _, With_L_1 (ext := .head) _
  | n+1, One_R,        With_L_1 (ext := .head) _
  | n+1, Imp_R _,      With_L_1 (ext := .head) _
  | n+1, Up_R _,       With_L_1 (ext := .head) _
  | n+1, Down_R _ _,   With_L_1 (ext := .head) _
  -- With_L_2 (.head) mismatches
  | n+1, Plus_R_1 _,   With_L_2 (ext := .head) _
  | n+1, Plus_R_2 _,   With_L_2 (ext := .head) _
  | n+1, Top_R,        With_L_2 (ext := .head) _
  | n+1, Tensor_R _ _, With_L_2 (ext := .head) _
  | n+1, One_R,        With_L_2 (ext := .head) _
  | n+1, Imp_R _,      With_L_2 (ext := .head) _
  | n+1, Up_R _,       With_L_2 (ext := .head) _
  | n+1, Down_R _ _,   With_L_2 (ext := .head) _
  -- Tensor_L (.head) mismatches
  | n+1, Plus_R_1 _,   Tensor_L (ext := .head) _
  | n+1, Plus_R_2 _,   Tensor_L (ext := .head) _
  | n+1, Top_R,        Tensor_L (ext := .head) _
  | n+1, One_R,        Tensor_L (ext := .head) _
  | n+1, With_R _ _,   Tensor_L (ext := .head) _
  | n+1, Imp_R _,      Tensor_L (ext := .head) _
  | n+1, Up_R _,       Tensor_L (ext := .head) _
  | n+1, Down_R _ _,   Tensor_L (ext := .head) _
  -- One_L (.head) mismatches
  | n+1, Plus_R_1 _,   One_L (ext := .head) _
  | n+1, Plus_R_2 _,   One_L (ext := .head) _
  | n+1, Top_R,        One_L (ext := .head) _
  | n+1, Tensor_R _ _, One_L (ext := .head) _
  | n+1, With_R _ _,   One_L (ext := .head) _
  | n+1, Imp_R _,      One_L (ext := .head) _
  | n+1, Up_R _,       One_L (ext := .head) _
  | n+1, Down_R _ _,   One_L (ext := .head) _
  -- Imp_L (.head) mismatches
  | n+1, Plus_R_1 _,   Imp_L (ext := .head) _ _ _
  | n+1, Plus_R_2 _,   Imp_L (ext := .head) _ _ _
  | n+1, Top_R,        Imp_L (ext := .head) _ _ _
  | n+1, Tensor_R _ _, Imp_L (ext := .head) _ _ _
  | n+1, One_R,        Imp_L (ext := .head) _ _ _
  | n+1, With_R _ _,   Imp_L (ext := .head) _ _ _
  | n+1, Up_R _,       Imp_L (ext := .head) _ _ _
  | n+1, Down_R _ _,   Imp_L (ext := .head) _ _ _
  -- Up_L (.head) mismatches
  | n+1, Plus_R_1 _,   Up_L (ext := .head) _ _
  | n+1, Plus_R_2 _,   Up_L (ext := .head) _ _
  | n+1, Top_R,        Up_L (ext := .head) _ _
  | n+1, Tensor_R _ _, Up_L (ext := .head) _ _
  | n+1, One_R,        Up_L (ext := .head) _ _
  | n+1, With_R _ _,   Up_L (ext := .head) _ _
  | n+1, Imp_R _,      Up_L (ext := .head) _ _
  | n+1, Down_R _ _,   Up_L (ext := .head) _ _
  -- Down_L (.head) mismatches
  | n+1, Plus_R_1 _,   Down_L (ext := .head) _
  | n+1, Plus_R_2 _,   Down_L (ext := .head) _
  | n+1, Top_R,        Down_L (ext := .head) _
  | n+1, Tensor_R _ _, Down_L (ext := .head) _
  | n+1, One_R,        Down_L (ext := .head) _
  | n+1, With_R _ _,   Down_L (ext := .head) _
  | n+1, Imp_R _,      Down_L (ext := .head) _
  | n+1, Up_R _,       Down_L (ext := .head) _ =>
    simp only [cons_n] at ctx
    injection ctx with head_eq
    cases head_eq
    -- injection head_eq with m_eq hφ
    -- subst m_eq
    -- have := eq_of_heq hφ
    -- contradiction

termination_by (φ.size, 𝒟.size, ℰ.size)
decreasing_by sorry
