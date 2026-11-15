import MathProject.ProofTheory.Adjoint.ADJE
import MathProject.ProofTheory.Adjoint.Split

/-! Admissible for Multicut and Cut Elimination (Architecture A: Staged Elimination) -/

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
  -- =========================================================================
  -- ステージ 1: n = 0 のケース (Weakening')
  -- =========================================================================
  match h_n : n with
  | 0 =>
    simp only [cons_n] at ctx
    subst ctx
    rw [iff_zero] at h
    have hW : ∀ x ∈ Γ₁, 𝒲 ∈ σ x.1 := fun x hx => (σ.monotone (side₁ x hx)) h
    have ℰ' := Weakening' hW ℰ
    exact Exchange ℰ'
  | n + 1 =>
    -- =======================================================================
    -- ステージ 2: ℰ の公理・構造規則・可換規則 (𝒟 を分解せずに処理)
    -- =======================================================================
    match hℰ : ℰ with
    -- ## ℰ = Id
    | .Id =>
      match n with
      | 0 =>
        simp only [cons_n] at ctx
        injection ctx with head_eq _
        injection head_eq
        subst_vars
        simp only [append_nil] at perm
        exact Exchange 𝒟
      | _ + 1 =>
        simp only [cons_n] at ctx
        injection ctx with _ tail_eq
        contradiction

    -- ## ℰ の構造規則
    | Weakening (Γ := Φ₂) (C := C) h𝒲 ℰ₁ =>
      match n with
      | 0 =>
        simp only [cons_n] at ctx
        injection ctx with head_eq
        injection head_eq
        subst_vars
        rw [←iff_zero] at h𝒲
        have cut : Derivation (Γ₁ ++ Φ₂) C := Multicut 0 side₁ side₂ h𝒲 𝒟 ℰ₁
        exact Exchange cut
      | n + 1 =>
        simp only [cons_n] at ctx
        injection ctx
        subst_vars
        have h' := mu_more_than_two (by omega) m h
        have cut : Derivation (Γ₁ ++ Γ₂) C := Multicut (n + 1) side₁ side₂ h' 𝒟 ℰ₁
        exact Exchange cut

    | Contraction (C := C) h𝒞 ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq
      obtain ⟨rfl, rfl⟩ := head_eq
      subst_vars
      have h' := (iff_two (n := n + 2) (by omega) m).mpr h𝒞
      have cut : Derivation (Γ₁ ++ Γ₂) C := Multicut (n + 2) side₁ side₂ h' 𝒟 ℰ₁
      exact Exchange cut

    -- ## ℰ の右規則 (可換ケース)
    | Plus_R_1 (A := α) (B := β) ℰ₁ => sorry
    | Plus_R_2 (A := α) (B := β) ℰ₁ => sorry
    | Top_R => sorry
    | Tensor_R (perm := perm') (A := α) (B := β) ℰ₁ ℰ₂ => sorry
    | With_R (A := α) (B := β) ℰ₁ ℰ₂ => sorry
    | Imp_R (A := α) (B := β) ℰ₁ => sorry
    | Up_R (A := α) ℰ₁ => sorry
    | Down_R (A := α) side' ℰ₁ => sorry
    | One_R => contradiction

    -- ## ℰ の左規則 (.there: 脇論理式の可換ケース)
    | Zero_L (ext := .there ext) => sorry
    | Plus_L (ext := .there ext) (A := α) (B := β) ℰ₁ ℰ₂ => sorry
    | Tensor_L (ext := .there ext) (A := α) (B := β) ℰ₁ => sorry
    | One_L (ext := .there ext) ℰ₁ => sorry
    | With_L_1 (ext := .there ext) (A := α) (B := β) ℰ₁ => sorry
    | With_L_2 (ext := .there ext) (A := α) (B := β) ℰ₁ => sorry
    | Imp_L (ext := .there ext) (perm := perm') (A := α) (B := β) side' ℰ₁ ℰ₂ => sorry
    | Up_L (ext := .there ext) (A := α) side' ℰ₁ => sorry
    | Down_L (ext := .there ext) (A := α) ℰ₁ => sorry

    -- =======================================================================
    -- ステージ 3: ℰ は主規則 (.head の左規則) のみ！
    -- ここで初めて 𝒟 を分解する (各結合子ごとに主規則と 𝒟 の可換ケース)
    -- =======================================================================
    -- ### 1. Imp 主規則ケース
    | Imp_L (m := m') (Γ₁ := Φ₁) (Γ₂ := Φ₂) (ext := .head) (perm := perm') (A := α) (B := β) side' ℰ₁ ℰ₂ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      rw [←tail_eq] at perm'
      subst_vars
      -- ここで φ = Imp α β が確定！ 𝒟 をマッチ
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, α.Imp β⟩ Γ₂) C := Imp_L side' ℰ₁ ℰ₂
        subst_vars
        match n with
        | 0 =>
          exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      -- 主規則ペア: Imp_R vs Imp_L (head)
      | Imp_R 𝒟₁ =>
        subst_vars
        have 𝒟 := Imp_R 𝒟₁
        have ⟨i, j, eq', Φ₁', Φ₂', perm'', perm₁, perm₂⟩ := perm_cons_n_split ⟨m, Imp α β⟩ n perm'
        rw [←DoI_of_permList (perm := perm₁)] at side'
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
        | i + 1, 0 =>
          simp only [Nat.add_zero] at eq'
          simp only [cons_n] at perm₂ ℰ₂'
          have hi := eq' ▸ mu_more_than_two (by omega) m h
          have hΓ₁ := contraction_of_mu (by omega) h side₁
          have perm₃ : PermList (Γ₁ ++ Φ₁' ++ (Γ₁ ++ Φ₂')) (Γ₁ ++ Γ₁ ++ (Φ₁' ++ Φ₂')) := inferInstance
          have perm₄ : PermList (Γ₁ ++ (Φ₁' ++ Φ₂')) (Γ₁ ++ Γ₂) := inferInstance
          have cut₁ : Derivation (Γ₁ ++ Φ₁') α := Multicut (i + 1) side₁ le_rfl hi 𝒟 ℰ₁'
          have cut₂ : Derivation (⟨m, α⟩ :: Γ₁ ++ Φ₂') C := Multicut 1 (by grind) side₂ mu_one 𝒟₁ ℰ₂'
          have cut₃ : Derivation (Γ₁ ++ Φ₁' ++ (Γ₁ ++ Φ₂')) C := Multicut 1 (DoI.append.mpr ⟨side₁, DoI.cons_n side'⟩) side₂ mu_one cut₁ cut₂
          have := Exchange (perm := perm₃) cut₃
          have cut₄ := Contraction' hΓ₁ this
          exact Exchange (perm := perm₄.trans perm) cut₄
        | 0, j + 1 =>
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
        | i + 1, j + 1 => sorry
      | _ => sorry

    -- ### 2. Plus 主規則ケース
    | Plus_L (ext := .head) (A := α) (B := β) ℰ₁ ℰ₂ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      -- ここで φ = Plus α β が確定！ 異種右規則 (Tensor_R, Imp_R 等) は型チェックで自動排除！
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, α.Plus β⟩ Γ₂) C := Plus_L (ext := .head) ℰ₁ ℰ₂
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      -- 主規則ペア: Plus_R_1 / Plus_R_2 vs Plus_L (head)
      | Plus_R_1 𝒟₁ => sorry
      | Plus_R_2 𝒟₁ => sorry
      -- 𝒟 のその他の可換ケースを一括処理
      | _ => sorry

    -- ### 3. Zero 主規則ケース (Zero_R は存在しないので 𝒟 の可換ケースと Id のみ)
    | Zero_L (ext := .head) =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, Zero⟩ Γ₂) C := Zero_L (ext := .head)
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | _ => sorry

    -- ### 4. With_L_1 主規則ケース
    | With_L_1 (ext := .head) (A := α) (B := β) ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, α.With β⟩ Γ₂) C := With_L_1 (B := β) (ext := .head) ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | With_R 𝒟₁ 𝒟₂ => sorry
      | _ => sorry

    -- ### 5. With_L_2 主規則ケース
    | With_L_2 (ext := .head) (A := α) (B := β) ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, α.With β⟩ Γ₂) C := With_L_2 (A := α) (ext := .head) ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | With_R 𝒟₁ 𝒟₂ => sorry
      | _ => sorry

    -- ### 6. Tensor 主規則ケース
    | Tensor_L (ext := .head) (A := α) (B := β) ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, α.Tensor β⟩ Γ₂) C := Tensor_L (ext := .head) ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | Tensor_R 𝒟₁ 𝒟₂ => sorry
      | _ => sorry

    -- ### 7. One 主規則ケース
    | One_L (ext := .head) ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, One⟩ Γ₂) C := One_L (ext := .head) ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | One_R => sorry
      | _ => sorry

    -- ### 8. Up 主規則ケース
    | Up_L (h := h_le) (ext := .head) (A := α) side' ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, Up h_le α⟩ Γ₂) C := Up_L (h := h_le) (ext := .head) side' ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | Up_R 𝒟₁ => sorry
      | _ => sorry

    -- ### 9. Down 主規則ケース
    | Down_L (h := h_le) (ext := .head) (A := α) ℰ₁ =>
      simp only [cons_n] at ctx
      injection ctx with head_eq tail_eq
      injection head_eq with m_eq eq
      subst m_eq
      have eq' := eq_of_heq eq
      subst eq'
      subst_vars
      match h𝒟 : 𝒟 with
      | .Id =>
        have ℰ : Derivation (cons_n (n + 1) ⟨m, Down h_le α⟩ Γ₂) C := Down_L (h := h_le) (ext := .head) ℰ₁
        subst_vars
        match n with
        | 0 => exact Exchange (perm := perm) ℰ
        | n + 1 =>
          rw [iff_two (by omega)] at h
          have ℰ' := Contraction_n (n + 1) h ℰ
          exact Exchange (perm := perm) ℰ'
      | Down_R side' 𝒟₁ => sorry
      | _ => sorry

termination_by (φ.size, 𝒟.size, ℰ.size)
decreasing_by sorry
