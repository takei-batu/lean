import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.ADJE
import MathProject.ProofTheory.Adjoint.Split

/-!
# Basic Definitions and Structures for Multicut

Data structures, multiplicity predicates (`μ`), rule/formula classification tags,
lexicographic termination order (`≺ᶜᵘᵗ`), and the induction hypothesis `CutIH`.
-/

open Formula Derivation
open scoped Multiset

variable {M : Type} [Preorder M]

-- =============================================================================
-- 0. Multiplicity (`μ`) and Iterated Contraction (`Contraction_n`)
-- =============================================================================

variable [HasSigma M] {n : ℕ}

@[simp]
def mu (m : M) : Set ℕ :=
  {n : ℕ | (n = 0 ∧ 𝖶 ∈ σ m) ∨ n = 1 ∨ (n ≥ 2 ∧ 𝖢 ∈ σ m)}

notation "μ" => mu

lemma iff_zero (m : M) : 0 ∈ μ m ↔ 𝖶 ∈ σ m := by simp

lemma iff_one (m : M) : 1 ∈ μ m ↔ True := by simp

lemma mu_one {m : M} : 1 ∈ μ m := by simp

lemma iff_two (h : n ≥ 2) (m : M) : n ∈ μ m ↔ 𝖢 ∈ σ m := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h, h0, h1]

/-- if n ≥ 2 and n ∈ μ m, then n-1 ∈ μ m -/
lemma mu_more_than_two (h : n + 1 ≥ 2) (m : M) (side : n + 1 ∈ μ m) : n ∈ μ m := by
  match n with
  | 0 => omega
  | 1 => exact mu_one
  | n + 2 => rw [iff_two h] at side; rwa [iff_two (by omega)]

/-- If `i ≥ 1` and `𝖢 ∈ σ m`, then `i ∈ μ m`. -/
lemma mu_of_ge_one {i : ℕ} {m : M} (hi : i ≥ 1) (hC : 𝖢 ∈ σ m) : i ∈ μ m := by
  match i with
  | 0 => omega
  | 1 => exact mu_one
  | i + 2 => rw [iff_two (by omega)]; exact hC

variable [HasOperator M] {𝒜 𝒞 : MFormula M} {Γ Γ₁ Γ₂ : Multiset (MFormula M)}

/-- If `n + 1 ≥ 2`, `n + 1 ∈ μ m`, and `Γ ≥ₘ m`, then every formula in `Γ` admits contraction. -/
lemma contraction_of_mu (h : n + 1 ≥ 2) {m : M} (side : n + 1 ∈ μ m) (h_doi : Γ ≥ₘ m) :
  ∀ x ∈ Γ, 𝖢 ∈ σ x.1 := by
  have hC : 𝖢 ∈ σ m := (iff_two h m).mp side
  intro x hx
  exact σ.monotone (h_doi x hx) hC

/-- Contraction by `n` times on `𝒜`. -/
def Contraction_n (n : ℕ) (h : n + 1 ∈ μ 𝒜.1)
  (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ) ⇒ 𝒞) :
  (𝒜 ::ₘ Γ) ⇒ 𝒞 := by
  match n with
  | 0 => exact ℰ
  | n + 1 =>
    have h2 : n + 2 ≥ 2 := by omega
    have hC : 𝖢 ∈ σ 𝒜.1 := (iff_two h2 𝒜.1).mp h
    rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.replicate_succ, Multiset.cons_add] at ℰ
    have ℰ' : (𝒜 ::ₘ (Multiset.replicate n 𝒜 + Γ)) ⇒ 𝒞 := Contraction hC ℰ
    rw [← Multiset.cons_add, ← Multiset.replicate_succ] at ℰ'
    exact Contraction_n n (mu_more_than_two h2 𝒜.1 h) ℰ'

-- =============================================================================
-- 1. Rule Classification (`RuleKind`, `leftPrincipal`, `actsOnCut`)
-- =============================================================================

/-- Classification of the last rule of a derivation for `Multicut` case dispatch. -/
inductive RuleKind where
| id
| struct
| left
| right
deriving DecidableEq

/-- Returns the `RuleKind` of the last rule applied in a derivation. -/
@[simp]
def Derivation.ruleKind : (Γ ⇒ 𝒞) → RuleKind
| .Identity => .id
| .Weakening _ _ | .Contraction _ _ => .struct
| .Plus_L (plus := _) _ _ | .Zero_L (zero := _) _
| .With_L_1 (with_ := _) _ | .With_L_2 (with_ := _) _
| .Tensor_L (tensor := _) _ | .One_L (one := _) _
| .Imp_L (imp := _) _ _ _ _ _
| .Down_L (down := _) _ | .Up_L (up := _) _ _ => .left
| .Plus_R_1 (plus := _) _ | .Plus_R_2 (plus := _) _
| .With_R (with_ := _) _ _ | .Top_R (top := _) _
| .Tensor_R (tensor := _) _ _ _ _ | .One_R (one := _)
| .Imp_R (imp := _) _ | .Down_R (down := _) _ _ | .Up_R (up := _) _ => .right

/-- The left principal formula of the last rule (for left and structural rules), or `none`. -/
@[simp]
def Derivation.leftPrincipal : (Γ ⇒ 𝒞) → Option (MFormula M)
| .Weakening (𝒜 := φ) _ _ => some φ
| .Contraction (𝒜 := φ) _ _ => some φ
| .Plus_L (plus := _) (A := A) (B := B) _ _ => some ⟨_, A.Plus B⟩
| .Zero_L (m := m) (zero := h) _ => some ⟨m, Formula.Zero (zero := h)⟩
| .With_L_1 (with_ := _) (A := A) (B := B) _ => some ⟨_, A.With B⟩
| .With_L_2 (with_ := _) (A := A) (B := B) _ => some ⟨_, A.With B⟩
| .Tensor_L (tensor := _) (A := A) (B := B) _ => some ⟨_, A.Tensor B⟩
| .One_L (m := m) (one := h) _ => some ⟨m, Formula.One (one := h)⟩
| .Imp_L (imp := _) (A := A) (B := B) _ _ _ _ _ => some ⟨_, A.Imp B⟩
| .Down_L (down := _) (h := h) (A := A) _ => some ⟨_, Down h A⟩
| .Up_L (up := _) (h := h) (A := A) _ _ => some ⟨_, Up h A⟩
| _ => none

/-- `ℰ.actsOnCut 𝒜` holds iff the last rule of `ℰ` is a left or structural rule
whose principal formula is the cut formula `𝒜`. -/
@[simp]
abbrev Derivation.actsOnCut (ℰ : Γ ⇒ 𝒞) (𝒜 : MFormula M) : Prop :=
  ℰ.leftPrincipal = some 𝒜

-- =============================================================================
-- 2. Lexicographic Order (`≺ᶜᵘᵗ`) and Induction Hypothesis (`CutIH`)
-- =============================================================================

infix:50 " ≺ᶜᵘᵗ " => Prod.Lex SubFormula (Prod.Lex SubDerivation SubDerivation)

/-- `ih (n' := n') (φ := φ) h_doi' h_mk' h_mu' hΔ' 𝒟' ℰ' h_lt : (Γ₁' + Γ₂') ⇒ 𝒞'`

Implicit: `{n' φ 𝒞' Γ₁' Γ₂' Δ'}` (`n'`, `φ` are not in the goal; pass them or concrete `𝒟'`, `ℰ'`).
Explicit:
1. `h_doi' : Γ₁' ≥ₘ φ.1`
2. `h_mk' : φ.1 ≥ 𝒞'.1`
3. `h_mu' : n' ∈ μ φ.1`
4. `hΔ' : Δ' = Multiset.replicate n' φ + Γ₂'`
5. `𝒟' : Γ₁' ⇒ φ`
6. `ℰ' : Δ' ⇒ 𝒞'`
7. `h_dec : (φ, ⟨Γ₁', φ, 𝒟'⟩, ⟨Δ', 𝒞', ℰ'⟩) ≺ᶜᵘᵗ (𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Δ, 𝒞, ℰ⟩)`

Building `h_dec`:
- Formula decreases (`φ ≺ᶠ 𝒜`): `.left _ _ <SubFormula>`
- Left derivation decreases (`𝒟' ≺ᴰ 𝒟`): `.right _ (.left _ _ <SubDerivation>)`
- Right derivation decreases (`ℰ' ≺ᴰ ℰ`): `.right _ (.right _ <SubDerivation>)` -/
abbrev CutIH {Δ : Multiset (MFormula M)} (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞) : Type :=
  ∀ {n' φ 𝒞'} {Γ₁' Γ₂' Δ' : Multiset (MFormula M)},
    Γ₁' ≥ₘ φ.1 → φ.1 ≥ 𝒞'.1 → n' ∈ μ φ.1 → (Δ' = Multiset.replicate n' φ + Γ₂') →
    (𝒟' : Γ₁' ⇒ φ) → (ℰ' : Δ' ⇒ 𝒞') →
    (φ, ⟨Γ₁', φ, 𝒟'⟩, ⟨Δ', 𝒞', ℰ'⟩) ≺ᶜᵘᵗ (𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Δ, 𝒞, ℰ⟩) →
    (Γ₁' + Γ₂') ⇒ 𝒞'

/-- Close a 1-step `≺ᶜᵘᵗ` termination goal
(subformula, left subderivation, or right subderivation). -/
macro "cut_dec" : tactic => `(tactic|
  first
  | (apply Prod.Lex.left; constructor; done)
  | (apply Prod.Lex.right; apply Prod.Lex.left; constructor; done)
  | (apply Prod.Lex.right; apply Prod.Lex.right; constructor; done))
