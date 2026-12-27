import MathProject.ProofTheory.Adjoint.ADJE

/-! -/


/-- x :: Δ から Φ₁ を抜いた残りが Φ₂ なら、x は Φ₁ に入るか、Φ₂ に残るかのどちらか -/
inductive ExtractListConsSplit {α : Type} (x : α) (Δ : List α) (Φ₁ Φ₂ : List α) : Type where
| in_left {Φ₁' : List α} (hx : Extract x Φ₁ Φ₁') (h : ExtractList Φ₁' Δ Φ₂) :
    ExtractListConsSplit x Δ Φ₁ Φ₂
| in_right {Φ₂' : List α} (heq : Φ₂ = x :: Φ₂') (h : ExtractList Φ₁ Δ Φ₂') :
    ExtractListConsSplit x Δ Φ₁ Φ₂

/-- 1ステップの文脈分割補題 -/
def extractList_cons_split {α : Type} {x : α} {Δ : List α} :
  {Φ₁ Φ₂ : List α} → (h : ExtractList Φ₁ (x :: Δ) Φ₂) → ExtractListConsSplit x Δ Φ₁ Φ₂
| [], _, ExtractList.nil =>
  ExtractListConsSplit.in_right rfl ExtractList.nil
| _ :: _, _, ExtractList.cons (ext := Extract.head) h_tail =>
  ExtractListConsSplit.in_left Extract.head h_tail
| _ :: _, _, ExtractList.cons (ext := Extract.there hy_tail) h_tail =>
  match extractList_cons_split h_tail with
  | ExtractListConsSplit.in_left hx_tail h_rest =>
    ExtractListConsSplit.in_left (Extract.there hx_tail) (ExtractList.cons (ext := hy_tail) h_rest)
  | ExtractListConsSplit.in_right heq h_rest =>
    ExtractListConsSplit.in_right heq (ExtractList.cons (ext := hy_tail) h_rest)

open ADJE Derivation

variable {M : Type} [Preorder M]

/-- cons_n n 𝒜 Γ₂ から x を1個抜いた残りが Γ₂' ならば、
    1. n = n' + 1 で x = 𝒜 かつ Γ₂' = cons_n n' 𝒜 Γ₂ であるか、
    2. Γ₂ から x を抜いた残りが Γ₂'' で Γ₂' = cons_n n 𝒜 Γ₂'' であるかのどちらか -/
inductive ExtractConsNSplit {M : Type} [Preorder M] (x 𝒜 : MFormula M) :
    (n : Nat) → (Γ₂ Γ₂' : List (MFormula M)) → Type where
| in_cons_n {n' : Nat} {Γ₂ : List (MFormula M)} (heq : x = 𝒜) :
    ExtractConsNSplit x 𝒜 (n' + 1) Γ₂ (cons_n n' 𝒜 Γ₂)
| in_tail {n : Nat} {Γ₂ Γ₂'' : List (MFormula M)} (ext : Extract x Γ₂ Γ₂'') :
    ExtractConsNSplit x 𝒜 n Γ₂ (cons_n n 𝒜 Γ₂'')

def extract_cons_n_split {M : Type} [Preorder M] {x 𝒜 : MFormula M} :
{n : Nat} → {Γ₂ Γ₂' : List (MFormula M)} →
Extract x (cons_n n 𝒜 Γ₂) Γ₂' → ExtractConsNSplit x 𝒜 n Γ₂ Γ₂'
| 0, _, _, ext =>
  ExtractConsNSplit.in_tail ext
| _ + 1, _, _, Extract.head =>
  ExtractConsNSplit.in_cons_n rfl
| _ + 1, _, _, Extract.there ext' =>
  match extract_cons_n_split ext' with
  | ExtractConsNSplit.in_cons_n heq =>
    ExtractConsNSplit.in_cons_n heq
  | ExtractConsNSplit.in_tail ext_tail =>
    ExtractConsNSplit.in_tail ext_tail

/-- cons_n (n + 1) ⟨m, φ⟩ Γ₂ = 𝒜 :: Γ' かつ Extract ⟨l, ψ⟩ Γ' Γ₂' のとき、
    1. n = n' + 1, l = m, ψ = φ, 𝒜 = ⟨m, φ⟩, Γ₂' = cons_n n' ⟨m, φ⟩ Γ₂ であるか、
    2. 𝒜 = ⟨m, φ⟩, Extract ⟨l, ψ⟩ Γ₂ Γ₂'', Γ₂' = cons_n n ⟨m, φ⟩ Γ₂'' であるかのどちらか -/
inductive ExtractThereConsNSplit {M : Type} [Preorder M]
    {m : M} (φ : Formula m) (Γ₂ : List (MFormula M)) :
    {l : M} → (ψ : Formula l) →
    (n : Nat) → (𝒜 : MFormula M) → (Γ₂' : List (MFormula M)) → Type where
| in_cons_n {n' : Nat} :
    ExtractThereConsNSplit φ Γ₂ φ (n' + 1) ⟨m, φ⟩ (cons_n n' ⟨m, φ⟩ Γ₂)
| in_tail {l : M} {ψ : Formula l} {n : Nat} {Γ₂'' : List (MFormula M)}
    (ext : Extract ⟨l, ψ⟩ Γ₂ Γ₂'') :
    ExtractThereConsNSplit φ Γ₂ ψ n ⟨m, φ⟩ (cons_n n ⟨m, φ⟩ Γ₂'')

def extract_there_cons_n_split {M : Type} [Preorder M]
    {l m : M} {ψ : Formula l} {φ : Formula m}
    {n : Nat} {𝒜 : MFormula M} {Γ₂ Γ' Γ₂' : List (MFormula M)}
    (ctx : cons_n (n + 1) ⟨m, φ⟩ Γ₂ = 𝒜 :: Γ')
    (ext : Extract ⟨l, ψ⟩ Γ' Γ₂') :
    ExtractThereConsNSplit φ Γ₂ ψ n 𝒜 Γ₂' := by
  simp only [cons_n] at ctx
  injection ctx with head_eq tail_eq
  subst head_eq tail_eq
  rcases extract_cons_n_split ext with ⟨heq⟩ | ⟨ext_tail⟩
  · injection heq with m_eq φ_eq
    subst m_eq
    cases eq_of_heq φ_eq
    exact ExtractThereConsNSplit.in_cons_n
  · exact ExtractThereConsNSplit.in_tail ext_tail

/-- cons_n n x Γ₂ から Φ₁ を抜いた残りが Φ₂ ならば、
    x は Φ₁ に i 個、Φ₂ に j 個分配され、i + j = n となる -/
structure PermConsNSplit (𝒜 : MFormula M)
    (n : Nat) (Γ₂ Φ₁ Φ₂ : List (MFormula M)) : Type where
  i : Nat
  j : Nat
  sum_eq : i + j = n
  Φ₁' : List (MFormula M)
  Φ₂' : List (MFormula M)
  perm_Γ : PermList (Φ₁' ++ Φ₂') Γ₂
  perm_Φ₁ : PermList (cons_n i 𝒜 Φ₁') Φ₁
  perm_Φ₂ : PermList (cons_n j 𝒜 Φ₂') Φ₂

/-- Φ₁ ++ Φ₂ から x を1個抜いた残りが L' なら、x は Φ₁ から抜かれたか Φ₂ から抜かれたかのどちらか -/
inductive ExtractAppendSplit {α : Type} (x : α) : List α → List α → List α → Type where
| in_left {Φ₁ Φ₁' Φ₂ : List α} (hx : Extract x Φ₁ Φ₁') : ExtractAppendSplit x Φ₁ Φ₂ (Φ₁' ++ Φ₂)
| in_right {Φ₁ Φ₂ Φ₂' : List α} (hx : Extract x Φ₂ Φ₂') : ExtractAppendSplit x Φ₁ Φ₂ (Φ₁ ++ Φ₂')

def extract_append_split {α : Type} {x : α} :
{Φ₁ Φ₂ L' : List α} → Extract x (Φ₁ ++ Φ₂) L' → ExtractAppendSplit x Φ₁ Φ₂ L'
| [], _, _, hx => ExtractAppendSplit.in_right hx
| _ :: _, _, _, Extract.head => ExtractAppendSplit.in_left Extract.head
| _ :: _, _, _, Extract.there hx' =>
  match extract_append_split hx' with
  | ExtractAppendSplit.in_left hx₁ => ExtractAppendSplit.in_left (Extract.there hx₁)
  | ExtractAppendSplit.in_right hx₂ => ExtractAppendSplit.in_right hx₂

/-- n ステップの文脈分割定理 -/
def perm_cons_n_split {M : Type} [Preorder M] (𝒜 : MFormula M)
    (n : Nat) {Γ₂ Φ₁ Φ₂ : List (MFormula M)}
    (h : PermList (Φ₁ ++ Φ₂) (cons_n n 𝒜 Γ₂)) :
    PermConsNSplit 𝒜 n Γ₂ Φ₁ Φ₂ :=
  match n with
  | 0 =>
    { i := 0
      j := 0
      sum_eq := rfl
      Φ₁' := Φ₁
      Φ₂' := Φ₂
      perm_Γ := h
      perm_Φ₁ := PermList.refl Φ₁
      perm_Φ₂ := PermList.refl Φ₂ }
  | n + 1 =>
    match extractList_cons_split h with
    | ExtractListConsSplit.in_right heq _ => nomatch heq
    | ExtractListConsSplit.in_left hx h_rest =>
      match extract_append_split hx with
      | ExtractAppendSplit.in_left hx₁ =>
        let ih := perm_cons_n_split 𝒜 n h_rest
        { i := ih.i + 1
          j := ih.j
          sum_eq := by have := ih.sum_eq; omega
          Φ₁' := ih.Φ₁'
          Φ₂' := ih.Φ₂'
          perm_Γ := ih.perm_Γ
          perm_Φ₁ := ExtractList.cons (ext := hx₁) ih.perm_Φ₁
          perm_Φ₂ := ih.perm_Φ₂ }
      | ExtractAppendSplit.in_right hx₂ =>
        let ih := perm_cons_n_split 𝒜 n h_rest
        { i := ih.i
          j := ih.j + 1
          sum_eq := by have := ih.sum_eq; omega
          Φ₁' := ih.Φ₁'
          Φ₂' := ih.Φ₂'
          perm_Γ := ih.perm_Γ
          perm_Φ₁ := ih.perm_Φ₁
          perm_Φ₂ := ExtractList.cons (ext := hx₂) ih.perm_Φ₂ }
