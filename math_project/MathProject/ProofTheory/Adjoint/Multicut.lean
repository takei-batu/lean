import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.Perm
import MathProject.ProofTheory.Adjoint.ADJE

/-!
# Admissibility of Multicut in ADJE (`Multicut`)

Pure lexicographic structural induction on `(φ, 𝒟, ℰ)` using `(≺ᶠ, ≺ᵈ, ≺ᵈ)`:
by carrying `p : Γ ~ᵖ cons_n n φ Γ₂` alongside `ℰ : Γ ⇒ C`, every recursive call
passes a direct syntactic subderivation (`𝒟' ≺ᵈ 𝒟` or `ℰ' ≺ᵈ ℰ`) without applying
`Exchange` to recursive inputs.

Separates `n = 0` (`weakening`) and `n + 1`, with 1 lemma per proof case:
- `identity` (Identity)
- `left_commutative` (Left Commutative: `𝒟`)
- `right_commutative` (Right Commutative: `ℰ`)
- `structural` (Structural: `Weakening` / `Contraction` on `φ`)
- `principal` (Principal: matching right rule in `𝒟` and left rule on `φ` in `ℰ`)
-/

open Formula Derivation

variable {M : Type} [Preorder M]

-- =============================================================================
-- 0. Basic Definitions (`cons_n`, `μ`)
-- =============================================================================

/-- `cons_n n 𝒜 Γ = 𝒜 :: ... :: 𝒜 :: Γ` (`n` copies of `𝒜` prepended to `Γ`). -/
@[reducible, simp]
def cons_n [HasOperator M] (n : Nat) (𝒜 : MFormula M) (Γ : List (MFormula M)) : List (MFormula M) :=
  match n with
  | 0 => Γ
  | n + 1 => 𝒜 :: cons_n n 𝒜 Γ

/-- `μ(m) := {n : Nat | (n = 0 ∧ 𝒲 ∈ σ(m)) ∨ n = 1 ∨ (n ≥ 2 ∧ 𝒞 ∈ σ(m))}`. -/
@[simp]
def mu (m : M) [HasSigma M] : Set Nat :=
  {n : Nat | (n = 0 ∧ 𝒲 ∈ σ m) ∨ n = 1 ∨ (n ≥ 2 ∧ 𝒞 ∈ σ m)}

notation "μ" => mu

-- =============================================================================
-- 1. Induction Hypothesis Abbreviations (`CutIH_Sub`, `CutIH_Left`, `CutIH_Right`)
-- =============================================================================

/-- IH for any strict subformula `ψ ≺ᶠ φ` (arbitrary `𝒟`, `ℰ`). -/
abbrev CutIH_Sub [HasSigma M] [HasOperator M] (φ : MFormula M) : Type :=
  ∀ {ψ : MFormula M} (h_sub : ψ ≺ᶠ φ)
    {n : Nat} {C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
    (h_doi : Γ₁ ≥ₘ ψ.1) (h_mk : ψ.1 ≥ C.1) (h_mu : n ∈ μ ψ.1)
    (p : Γ ~ᵖ cons_n n ψ Γ₂)
    (𝒟 : Γ₁ ⇒ ψ) (ℰ : Γ ⇒ C),
    (Γ₁ ++ Γ₂) ⇒ C

/-- IH for the same cut formula `φ` with a strict subderivation `𝒟' ≺ᵈ 𝒟` (arbitrary `ℰ'`). -/
abbrev CutIH_Left [HasSigma M] [HasOperator M]
  {Γ₁ : List (MFormula M)} {φ : MFormula M} (𝒟 : Γ₁ ⇒ φ) : Type :=
  ∀ {n : Nat} {C : MFormula M} {Γ₁' Γ₂ Γ : List (MFormula M)}
    (h_doi : Γ₁' ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n ∈ μ φ.1)
    (p : Γ ~ᵖ cons_n n φ Γ₂)
    (𝒟' : Γ₁' ⇒ φ) (ℰ' : Γ ⇒ C),
    (⟨Γ₁', φ, 𝒟'⟩ : MDerivation M) ≺ᵈ ⟨Γ₁, φ, 𝒟⟩ →
    (Γ₁' ++ Γ₂) ⇒ C

/-- IH for the same cut formula `φ` and same `𝒟`, with a strict subderivation `ℰ' ≺ᵈ ℰ`. -/
abbrev CutIH_Right [HasSigma M] [HasOperator M]
  {Γ₁ Γ : List (MFormula M)} {φ C : MFormula M}
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C) : Type :=
  ∀ {n : Nat} {C' : MFormula M} {Γ₂' Γ' : List (MFormula M)}
    (h_mk : φ.1 ≥ C'.1) (h_mu : n ∈ μ φ.1)
    (p' : Γ' ~ᵖ cons_n n φ Γ₂')
    (ℰ' : Γ' ⇒ C'),
    (⟨Γ', C', ℰ'⟩ : MDerivation M) ≺ᵈ ⟨Γ, C, ℰ⟩ →
    (Γ₁ ++ Γ₂') ⇒ C'

-- =============================================================================
-- 2. Base Case: `n = 0` (`weakening`)
-- =============================================================================

/-- Case `n = 0`: weaken every formula of `Γ₁` into `ℰ : Γ ⇒ C` (no IH needed). -/
def weakening [HasSigma M] [HasOperator M]
  {m : M} {C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ m) (hW : 𝒲 ∈ σ m) (p : Γ ~ᵖ Γ₂) (ℰ : Γ ⇒ C) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 3. Case 1: Identity (`n + 1`)
-- =============================================================================

/-- Identity: `𝒟` or `ℰ` ends in `Identity`. -/
def identity [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mu : n + 1 ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n (n + 1) φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C)
  (h_id : 𝒟.ruleKind = .id ∨ ℰ.ruleKind = .id) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 4. Case 2a: Left Commutative (`n + 1`, `𝒟` side)
-- =============================================================================

/-- Left Commutative: `𝒟` ends in a left or structural rule. -/
def left_commutative [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n + 1 ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n (n + 1) φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C)
  (h_D : 𝒟.ruleKind = .left ∨ 𝒟.ruleKind = .struct)
  (ih_left : CutIH_Left 𝒟) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 5. Case 2b: Right Commutative (`n + 1`, `ℰ` side)
-- =============================================================================

/-- Right Commutative: `ℰ` ends in a right rule, or a left/structural rule acting on `Γ₂`. -/
def right_commutative [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n + 1 ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n (n + 1) φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C)
  (h_E : ℰ.ruleKind = .right ∨ ((ℰ.ruleKind = .left ∨ ℰ.ruleKind = .struct) ∧ ℰ.actsOnCut p (n + 1) = false))
  (ih_right : CutIH_Right 𝒟 ℰ) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 6. Case 3: Structural (`n + 1`, `Weakening` / `Contraction` on `φ` in `ℰ`)
-- =============================================================================

/-- Structural: `ℰ` ends in `Weakening` or `Contraction` acting on `φ`. -/
def structural [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n + 1 ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n (n + 1) φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C)
  (h_struct : ℰ.ruleKind = .struct) (h_cut : ℰ.actsOnCut p (n + 1) = true)
  (ih_right : CutIH_Right 𝒟 ℰ) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 7. Case 4: Principal (`n + 1`, right rule in `𝒟` × left rule on `φ` in `ℰ`)
-- =============================================================================

/-- Principal: `𝒟` ends in a right rule and `ℰ` ends in a left logical rule acting on `φ`. -/
def principal [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n + 1 ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n (n + 1) φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut p (n + 1) = true)
  (ih_right : CutIH_Right 𝒟 ℰ)
  (ih_sub : CutIH_Sub φ) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

-- =============================================================================
-- 8. Main Theorem: Admissibility of Multicut in ADJE (Theorem 3.1.1)
-- =============================================================================

/-- Generalized Multicut up to permutation on `ℰ` (lexicographic induction on `(φ, 𝒟, ℰ)`). -/
def Multicut_perm [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ Γ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n ∈ μ φ.1)
  (p : Γ ~ᵖ cons_n n φ Γ₂)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : Γ ⇒ C) :
  (Γ₁ ++ Γ₂) ⇒ C := by
  sorry

/-- Theorem 3.1.1: Admissibility of Multicut in cut-free ADJE. -/
def Multicut [HasSigma M] [HasOperator M]
  {n : Nat} {φ C : MFormula M} {Γ₁ Γ₂ : List (MFormula M)}
  (h_doi : Γ₁ ≥ₘ φ.1) (h_mk : φ.1 ≥ C.1) (h_mu : n ∈ μ φ.1)
  (𝒟 : Γ₁ ⇒ φ) (ℰ : cons_n n φ Γ₂ ⇒ C) :
  (Γ₁ ++ Γ₂) ⇒ C :=
  Multicut_perm h_doi h_mk h_mu (PermList.refl _) 𝒟 ℰ
