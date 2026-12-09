import Mathlib.Util.CountHeartbeats
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.ADJE

/-! -/

open Formula Derivation
open scoped Multiset

variable {M : Type} [Preorder M]

-- =============================================================================
-- 0. Basic Definitions (`cons_n`, `μ`, `RuleKind`, `actsOnCut`)
-- =============================================================================

@[reducible, simp]
def cons_n [HasOperator M] (n : ℕ) (𝒜 : MFormula M) (Γ : Multiset (MFormula M)) :
  Multiset (MFormula M) :=
  match n with
  | 0 => Γ
  | n + 1 => 𝒜 ::ₘ cons_n n 𝒜 Γ

theorem cons_n_zero [HasOperator M] {n : ℕ} {𝒜 : MFormula M} {Γ : Multiset (MFormula M)} :
  cons_n n 𝒜 Γ = 0 → Γ = 0 := by
  intro h
  match n with
  | 0 => simp only [cons_n] at h; assumption
  | n+1 => simp only [cons_n, Multiset.cons_ne_zero] at h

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

variable [HasOperator M] {𝒜 𝒞 : MFormula M} {Γ Γ₁ Γ₂ : Multiset (MFormula M)}

/-- wip -/
lemma contraction_of_mu (h : n + 1 ≥ 2) {m : M} (side : n + 1 ∈ μ m) (h_doi : Γ ≥ₘ m) :
  ∀ x ∈ Γ, 𝖢 ∈ σ x.1 := by
  have hC : 𝖢 ∈ σ m := (iff_two h m).mp side
  intro x hx
  exact σ.monotone (h_doi x hx) hC

/-- Contraction by `n` times on `𝒜`. -/
def Contraction_n (n : ℕ) (h : n + 1 ∈ μ 𝒜.1) (ℰ : cons_n (n + 1) 𝒜 Γ ⇒ 𝒞) :
  (𝒜 ::ₘ Γ) ⇒ 𝒞 :=
  match n with
  | 0 => ℰ
  | n + 1 =>
    have h2 : n + 2 ≥ 2 := by omega
    have hC : 𝖢 ∈ σ 𝒜.1 := (iff_two h2 𝒜.1).mp h
    Contraction_n n (mu_more_than_two h2 𝒜.1 h) (Contraction hC ℰ)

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

/-- Top-level connective tag of an `MFormula` (used to prune mismatched pairs in `principal`). -/
inductive OpKind where
| atom | imp | tensor | one | plus | zero | with_ | top | up | down | none
deriving DecidableEq

/-- Returns the top-level connective `OpKind` of an `MFormula`. -/
@[simp]
def MFormula.opKind : MFormula M → OpKind
| ⟨_, .Atom (atom := _) _⟩ => .atom
| ⟨_, .Imp (imp := _) _ _⟩ => .imp
| ⟨_, .Tensor (tensor := _) _ _⟩ => .tensor
| ⟨_, .One (one := _)⟩ => .one
| ⟨_, .Plus (plus := _) _ _⟩ => .plus
| ⟨_, .Zero (zero := _)⟩ => .zero
| ⟨_, .With (with_ := _) _ _⟩ => .with_
| ⟨_, .Top (top := _)⟩ => .top
| ⟨_, .Up (up := _) _ _⟩ => .up
| ⟨_, .Down (down := _) _ _⟩ => .down

/-- Returns the `OpKind` of the left principal formula of a left rule, or `.none`. -/
@[simp]
def Derivation.leftOpKind : (Γ ⇒ 𝒞) → OpKind
| .Plus_L (plus := _) _ _ => .plus
| .Zero_L (zero := _) _ => .zero
| .With_L_1 (with_ := _) _ | .With_L_2 (with_ := _) _ => .with_
| .Tensor_L (tensor := _) _ => .tensor
| .One_L (one := _) _ => .one
| .Imp_L (imp := _) _ _ _ _ _ => .imp
| .Down_L (down := _) _ => .down
| .Up_L (up := _) _ _ => .up
| _ => .none

lemma leftOpKind_of_actsOnCut {ℰ : Γ ⇒ 𝒞} (hL : ℰ.ruleKind = .left) (h : ℰ.actsOnCut 𝒜) :
  ℰ.leftOpKind = 𝒜.opKind := by
  cases ℰ <;> simp? at hL h <;> subst h <;> rfl

-- =============================================================================
-- 1. Induction Hypothesis Abbreviation (`CutIH`)
-- =============================================================================

infix:50 " ≺ᶜᵘᵗ " => Prod.Lex SubFormula (Prod.Lex SubDerivation SubDerivation)

/-- `ih (n' := n') (φ := φ) h_doi' h_mk' h_mu' 𝒟' ℰ' h_lt : (Γ₁' + Γ₂') ⇒ 𝒞'`

Implicit: `{n' φ 𝒞' Γ₁' Γ₂'}` (`n'`, `φ` are not in the goal; pass them or concrete `𝒟'`, `ℰ'`).
Explicit:
1. `h_doi' : Γ₁' ≥ₘ φ.1`
2. `h_mk' : φ.1 ≥ 𝒞'.1`
3. `h_mu' : n' ∈ μ φ.1`
4. `𝒟' : Γ₁' ⇒ φ`
5. `ℰ' : cons_n n' φ Γ₂' ⇒ 𝒞'`
6. `h_dec : (φ, ⟨Γ₁', φ, 𝒟'⟩, ⟨cons_n n' φ Γ₂', 𝒞', ℰ'⟩) ≺ᶜᵘᵗ (𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Γ₂, 𝒞, ℰ⟩)`

Building `h_dec`:
- Formula decreases (`φ ≺ᶠ 𝒜`): `.left _ _ <SubFormula>`
- Left derivation decreases (`𝒟' ≺ᴰ 𝒟`): `.right _ (.left _ _ <SubDerivation>)`
- Right derivation decreases (`ℰ' ≺ᴰ ℰ`): `.right _ (.right _ <SubDerivation>)` -/
abbrev CutIH (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Γ₂ ⇒ 𝒞) : Type :=
  ∀ {n' φ 𝒞'} {Γ₁' Γ₂' : Multiset (MFormula M)}, Γ₁' ≥ₘ φ.1 → φ.1 ≥ 𝒞'.1 → n' ∈ μ φ.1 →
  (𝒟' : Γ₁' ⇒ φ) → (ℰ' : cons_n n' φ Γ₂' ⇒ 𝒞') →
  (φ, ⟨Γ₁', φ, 𝒟'⟩, ⟨cons_n n' φ Γ₂', 𝒞', ℰ'⟩) ≺ᶜᵘᵗ (𝒜, ⟨Γ₁, 𝒜, 𝒟⟩, ⟨Γ₂, 𝒞, ℰ⟩) →
  (Γ₁' + Γ₂') ⇒ 𝒞'

-- =============================================================================
-- 2. Base Case: `n = 0` (`weakening`)
-- =============================================================================

def weakening [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (hW : 𝖶 ∈ σ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Γ₂ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  have h_eq : (𝒟.getList : Multiset (MFormula M)) = Γ₁ := getList_eq 𝒟
  have h : ∀ x ∈ 𝒟.getList, 𝖶 ∈ σ x.1 := fun x hx =>
    σ.monotone (h_doi x (h_eq ▸ Multiset.mem_coe.mpr hx)) hW
  rw [← h_eq]
  exact Weakening' 𝒟.getList h ℰ

-- =============================================================================
-- 3. Case 1: Identity (`n + 1`)
-- =============================================================================

def identity
  (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_id : 𝒟.ruleKind = .id ∨ ℰ.ruleKind = .id) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  if hD : 𝒟.ruleKind = .id then
    match 𝒟 with
    | Identity => exact Contraction_n n h_mu ℰ
  else
    have hE : ℰ.ruleKind = .id := h_id.resolve_left hD
    generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ hE
    match ℰ with
    | Identity =>
      have ⟨h𝒞, h0⟩ := (Multiset.singleton_eq_cons_iff _).mp hΓ'.symm
      simpa [h𝒞, cons_n_zero h0] using 𝒟

-- =============================================================================
-- 4. Case 2a: Left Commutative (`n + 1`, `𝒟` side)
-- =============================================================================

def left_commutative
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .left ∨ 𝒟.ruleKind = .struct)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  if hS : 𝒟.ruleKind = .struct then
    match 𝒟 with
    | .Weakening (𝒜 := φ) (Γ := Δ) hW 𝒟' => sorry
    | .Contraction (𝒜 := φ) (Γ := Δ) hC 𝒟' => sorry
  else
    have hL : 𝒟.ruleKind = .left := h_D.resolve_right hS
    match 𝒟 with
    | .Plus_L (m := m) (plus := _) (A := A) (B := B) (Γ := Δ) 𝒟₁ 𝒟₂ => sorry
    | .Zero_L (m := m) (zero := _) Δ => sorry
    | .With_L_1 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ) 𝒟' => sorry
    | .With_L_2 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ) 𝒟' => sorry
    | .Tensor_L (m := m) (tensor := _) (A := A) (B := B) (Γ := Δ) 𝒟' => sorry
    | .One_L (m := m) (one := _) (Γ := Δ) 𝒟' => sorry
    | .Imp_L (m := m) (imp := _) (A := A) (B := B) Φ₁ Φ₂ h₁ 𝒟₁ 𝒟₂ => sorry
    | .Down_L (m := m) (l := l) (down := _) (h := h) (A := A) (Γ := Δ) 𝒟' => sorry
    | .Up_L (l := l) (m := m) (up := _) (h := h) (A := A) (Γ := Δ) h_side 𝒟' => sorry

-- =============================================================================
-- 5. Case 2b: Right Commutative (`n + 1`, `ℰ` side)
-- =============================================================================

def right_commutative [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .right ∨ ((ℰ.ruleKind = .left ∨ ℰ.ruleKind = .struct) ∧ ¬ℰ.actsOnCut 𝒜))
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ h_E ih
  if hR : ℰ.ruleKind = .right then
    match ℰ with
    | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) ℰ' => sorry
    | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) ℰ' => sorry
    | .With_R (m := m) (with_ := _) (A := A) (B := B) ℰ₁ ℰ₂ => sorry
    | .Top_R (m := m) (top := _) Δ => sorry
    | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ ℰ₁ ℰ₂ => sorry
    | .One_R (m := m) (one := _) => sorry
    | .Imp_R (m := m) (imp := _) (A := A) (B := B) ℰ' => sorry
    | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side ℰ' => sorry
    | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) ℰ' => sorry
  else
    have ⟨hLS, h_ncut⟩ := h_E.resolve_left hR
    if hS : ℰ.ruleKind = .struct then
      match ℰ with
      | .Weakening (𝒜 := φ) (Γ := Δ) hW ℰ' => sorry
      | .Contraction (𝒜 := φ) (Γ := Δ) hC ℰ' => sorry
    else
      have hL : ℰ.ruleKind = .left := hLS.resolve_right hS
      match ℰ with
      | .Plus_L (m := m) (plus := _) (A := A) (B := B) (Γ := Δ) ℰ₁ ℰ₂ => sorry
      | .Zero_L (m := m) (zero := _) Δ => sorry
      | .With_L_1 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ) ℰ' => sorry
      | .With_L_2 (m := m) (with_ := _) (A := A) (B := B) (Γ := Δ) ℰ' => sorry
      | .Tensor_L (m := m) (tensor := _) (A := A) (B := B) (Γ := Δ) ℰ' => sorry
      | .One_L (m := m) (one := _) (Γ := Δ) ℰ' => sorry
      | .Imp_L (m := m) (imp := _) (A := A) (B := B) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry
      | .Down_L (m := m) (l := l) (down := _) (h := h) (A := A) (Γ := Δ) ℰ' => sorry
      | .Up_L (l := l) (m := m) (up := _) (h := h) (A := A) (Γ := Δ) h_side ℰ' => sorry

-- =============================================================================
-- 6. Case 3: Structural (`n + 1`, `Weakening` / `Contraction` on `𝒜` in `ℰ`)
-- =============================================================================

def structural
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_struct : ℰ.ruleKind = .struct) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ h_struct h_cut ih
  match ℰ with
  | .Weakening (𝒜 := φ) (Γ := Δ) hW ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    have hΔ := ((Multiset.cons_inj_right 𝒜).mp hΓ').symm; subst Δ
    have h_mu' : n ∈ μ 𝒜.1 := by simp [hW] at h_mu ⊢; grind
    exact ih h_doi h_mk h_mu' 𝒟 ℰ' (.right _ (.right _ (.weakening hW ℰ')))
  | .Contraction (𝒜 := φ) (Γ := Δ) hC ℰ' =>
    simp only [actsOnCut, leftPrincipal, Option.some.injEq] at h_cut; subst φ
    have hΔ := ((Multiset.cons_inj_right 𝒜).mp hΓ').symm; subst Δ
    have h_mu' : n + 2 ∈ μ 𝒜.1 := by rw [iff_two (by omega)]; exact hC
    exact ih h_doi h_mk h_mu' 𝒟 ℰ' (.right _ (.right _ (.contraction hC ℰ')))

-- =============================================================================
-- 7. Case 4: Principal (`n + 1`, right rule in `𝒟` × left rule on `𝒜` in `ℰ`)
-- =============================================================================

-- #count_heartbeats in
-- set_option trace.profiler true in
set_option maxHeartbeats 400000 in
/-- Principal cut cases (`𝒟` right rule × `ℰ` left rule on `𝒜`).

Heartbeat benchmark (skeleton with `sorry`):
- Two-stage `match 𝒟` → `match ℰ` (`principal`): ~270k–290k heartbeats (measured: 281,585)
- Parallel `match 𝒟, ℰ` (`principal'`): ~1.3M–1.4M heartbeats (measured: 1,333,699) -/
def principal [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  match 𝒟 with
  | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂ =>
    match ℰ with
    | .With_L_1 (with_ := _) (Γ := Δ) ℰ' => sorry
    | .With_L_2 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .Top_R (m := m) (top := _) Δ =>
    cases ℰ <;> simp at h_E h_op
  | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    match ℰ with | .Tensor_L (tensor := _) (Γ := Δ) ℰ' => sorry
  | .One_R (m := m) (one := _) =>
    match ℰ with | .One_L (one := _) (Γ := Δ) ℰ' => sorry
  | .Imp_R (m := m) (imp := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Imp_L (imp := _) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry
  | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side 𝒟' =>
    match ℰ with | .Down_L (down := _) (Γ := Δ) ℰ' => sorry
  | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) 𝒟' =>
    match ℰ with | .Up_L (up := _) (Γ := Δ) h_side ℰ' => sorry

/- Benchmark comparison (parallel `match 𝒟, ℰ`: ~1.3M–1.4M heartbeats):
#count_heartbeats in
set_option maxHeartbeats 3000000 in
def principal' [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n (n + 1) 𝒜 Γ₂ ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : cons_n (n + 1) 𝒜 Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  match 𝒟, ℰ with
  | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) 𝒟',
    .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) 𝒟',
    .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂,
    .With_L_1 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂,
    .With_L_2 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ 𝒟₁ 𝒟₂,
    .Tensor_L (tensor := _) (Γ := Δ) ℰ' => sorry
  | .One_R (m := m) (one := _),
    .One_L (one := _) (Γ := Δ) ℰ' => sorry
  | .Imp_R (m := m) (imp := _) (A := A) (B := B) 𝒟',
    .Imp_L (imp := _) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry
  | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side 𝒟',
    .Down_L (down := _) (Γ := Δ) ℰ' => sorry
  | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) 𝒟',
    .Up_L (up := _) (Γ := Δ) h_side ℰ' => sorry
-/

-- =============================================================================
-- 8. Main Theorem: Admissibility of Multicut in ADJE (Theorem 3.1.1)
-- =============================================================================

def Multicut [DecidableEq M]
  {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : cons_n n 𝒜 Γ₂ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  match n with
  | 0 =>
    have hW : 𝖶 ∈ σ 𝒜.1 := by simpa using h_mu
    weakening h_doi hW 𝒟 ℰ
  | n + 1 =>
    have ih : CutIH 𝒟 ℰ := fun h_doi' h_mk' h_mu' 𝒟' ℰ' h_dec => Multicut h_doi' h_mk' h_mu' 𝒟' ℰ'
    match hD : 𝒟.ruleKind, hE : ℰ.ruleKind with
    | .id, _ => identity h_mu 𝒟 ℰ (Or.inl hD)
    | _, .id => identity h_mu 𝒟 ℰ (Or.inr hE)
    | .left, _ => left_commutative h_doi h_mk h_mu 𝒟 ℰ (Or.inl hD) ih
    | .struct, _ => left_commutative h_doi h_mk h_mu 𝒟 ℰ (Or.inr hD) ih
    | _, .right => right_commutative h_doi h_mk h_mu 𝒟 ℰ (Or.inl hE) ih
    | _, .struct =>
      if hAct : ℰ.actsOnCut 𝒜 then
        structural h_doi h_mk h_mu 𝒟 ℰ hE hAct ih
      else
        right_commutative h_doi h_mk h_mu 𝒟 ℰ (Or.inr ⟨Or.inr hE, hAct⟩) ih
    | .right, .left =>
      if hAct : ℰ.actsOnCut 𝒜 then
        principal h_doi h_mk h_mu 𝒟 ℰ hD hE hAct ih
      else
        right_commutative h_doi h_mk h_mu 𝒟 ℰ (Or.inr ⟨Or.inl hE, hAct⟩) ih
termination_by (𝒜, (⟨Γ₁, 𝒜, 𝒟⟩ : MDerivation M), (⟨cons_n n 𝒜 Γ₂, 𝒞, ℰ⟩ : MDerivation M))
decreasing_by exact h_dec
