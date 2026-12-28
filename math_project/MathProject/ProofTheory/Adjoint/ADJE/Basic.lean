import Mathlib.Data.Multiset.Basic
import MathProject.ProofTheory.Adjoint.DoI

/-!
# Multiset-based ADJE Derivations (`ADJE`)

Cut-free ADJE sequent calculus (`Derivation`, `⇒`, `⊢`) and ADJE with cut
(`Derivation'`, `⇒ᶜᵘᵗ`, `⊢ᶜᵘᵗ`) over `Multiset (MFormula M) → MFormula M → Type`,
with computable `Derivation.getList` / `getList_eq`, generalized structural rules
`Weakening'` / `Contraction'`, and structural well-foundedness `SubDerivation` (`≺ᴰ`).
-/

namespace ADJE

open Formula
open scoped Multiset

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/-- Sequent derivation for ADJE without cut over `Multiset`. -/
inductive Derivation :
Multiset (MFormula M) → MFormula M → Type where
/- Identity -/
| Identity {𝒜 : MFormula M} :
  Derivation {𝒜} 𝒜
/- Structural -/
| Weakening {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝖶 ∈ σ 𝒜.mode) → Derivation Γ 𝒞 → Derivation (𝒜 ::ₘ Γ) 𝒞
| Contraction {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝖢 ∈ σ 𝒜.mode) → Derivation (𝒜 ::ₘ 𝒜 ::ₘ Γ) 𝒞 → Derivation (𝒜 ::ₘ Γ) 𝒞
/- Plus and Zero (NOTE:　Γ : List (MFormula M) and explicit for Zero_L) -/
| Plus_L {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, B⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, A.Plus B⟩ ::ₘ Γ) 𝒞
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {𝒞 : MFormula M} (Γ : List (MFormula M)) :
  Derivation (⟨m, Zero⟩ ::ₘ Γ) 𝒞
-- no Zero_R
/- With and Top (NOTE:　Γ : List (MFormula M) and explicit for Top_R) -/
| With_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, A.With B⟩ ::ₘ Γ) 𝒞
| With_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, B⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, A.With B⟩ ::ₘ Γ) 𝒞
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.With B⟩
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] (Γ : List (MFormula M)) :
  Derivation Γ ⟨m, Top⟩
/- Tensor and One -/
| Tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, A.Tensor B⟩ ::ₘ Γ) 𝒞
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  Derivation Φ₁ ⟨m, A⟩ → Derivation Φ₂ ⟨m, B⟩ → Derivation (Φ₁ + Φ₂) ⟨m, A.Tensor B⟩
| One_L {m : M} [one : Allow (𝒪 m).one] {𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  Derivation Γ 𝒞 → Derivation (⟨m, One⟩ ::ₘ Γ) 𝒞
| One_R {m : M} [one : Allow (𝒪 m).one] :
  Derivation 0 ⟨m, One⟩
/- Imp -/
| Imp_L {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {𝒞 : MFormula M}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  (side : Φ₁ ≥ₘ m) → Derivation Φ₁ ⟨m, A⟩ → Derivation (⟨m, B⟩ ::ₘ Φ₂) 𝒞 →
  Derivation (⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂)) 𝒞
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩ → Derivation Γ ⟨m, A.Imp B⟩
/- Shift -/
| Down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation (⟨l, A⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, Down h A⟩ ::ₘ Γ) 𝒞
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  (side : Γ ≥ₘ l) → Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Down h A⟩
| Up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  (side : l ≥ 𝒞.mode) → Derivation (⟨l, A⟩ ::ₘ Γ) 𝒞 → Derivation (⟨m, Up h A⟩ ::ₘ Γ) 𝒞
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Up h A⟩

infix:45 " ⇒ᴱ " => Derivation
scoped infix:45 " ⇒ " => Derivation

@[pp_using_anonymous_constructor]
structure MDerivation (M : Type) [Preorder M] [HasOperator M] [HasSigma M] where
  antecedent : Multiset (MFormula M)
  succedent : MFormula M
  deriv : Derivation antecedent succedent

namespace Derivation

def getList [DecidableEq M]
  {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → List (MFormula M)
| .Identity (𝒜 := 𝒜) => [𝒜]
| .Weakening (𝒜 := 𝒜) _ 𝒟 => 𝒜 :: getList 𝒟
| .Contraction (𝒜 := 𝒜) _ 𝒟 => (getList 𝒟).erase 𝒜
| .Plus_L (plus := _) (A := A) (B := B) 𝒟 _ => ⟨_, A.Plus B⟩ :: (getList 𝒟).erase ⟨_, A⟩
| .Plus_R_1 (plus := _) 𝒟 => getList 𝒟
| .Plus_R_2 (plus := _) 𝒟 => getList 𝒟
| .Zero_L (m := m) (zero := _) Γ => ⟨m, Zero⟩ :: Γ
| .With_L_1 (with_ := _) (A := A) (B := B) 𝒟 => ⟨_, A.With B⟩ :: (getList 𝒟).erase ⟨_, A⟩
| .With_L_2 (with_ := _) (A := A) (B := B) 𝒟 => ⟨_, A.With B⟩ :: (getList 𝒟).erase ⟨_, B⟩
| .With_R (with_ := _) 𝒟₁ _ => getList 𝒟₁
| .Top_R (top := _) Γ => Γ
| .Tensor_L (tensor := _) (A := A) (B := B) 𝒟 =>
  ⟨_, A.Tensor B⟩ :: ((getList 𝒟).erase ⟨_, A⟩).erase ⟨_, B⟩
| .Tensor_R (tensor := _) _ _ 𝒟₁ 𝒟₂ => getList 𝒟₁ ++ getList 𝒟₂
| .One_L (m := m) (one := h) 𝒟 => ⟨m, Formula.One (one := h)⟩ :: getList 𝒟
| .One_R (one := _) => []
| .Imp_L (imp := _) (A := A) (B := B) _ _ _ 𝒟₁ 𝒟₂ =>
  ⟨_, A.Imp B⟩ :: (getList 𝒟₁ ++ (getList 𝒟₂).erase ⟨_, B⟩)
| .Imp_R (imp := _) (A := A) 𝒟 => (getList 𝒟).erase ⟨_, A⟩
| .Down_L (down := _) (h := h) (A := A) 𝒟 => ⟨_, Down h A⟩ :: (getList 𝒟).erase ⟨_, A⟩
| .Down_R (down := _) _ 𝒟 => getList 𝒟
| .Up_L (up := _) (h := h) (A := A) _ 𝒟 => ⟨_, Up h A⟩ :: (getList 𝒟).erase ⟨_, A⟩
| .Up_R (up := _) 𝒟 => getList 𝒟

@[simp]
lemma getList_eq [DecidableEq M]
  {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (𝒟 : Γ ⇒ 𝒞) :
  (𝒟.getList : Multiset (MFormula M)) = Γ := by
  induction 𝒟 <;>
    simp only [getList, ← Multiset.cons_coe, ← Multiset.coe_add,
    ← Multiset.coe_erase, Multiset.coe_nil, Multiset.erase_cons_head, *]; rfl

/-- Admissibility of generalized Weakening over `Multiset`. -/
def Weakening' {𝒞 : MFormula M} {Γ : Multiset (MFormula M)}
  (Γ₁ : List (MFormula M)) (h : ∀ x ∈ Γ₁, 𝖶 ∈ σ x.mode) (𝒟 : (Γ ⇒ 𝒞)) :
  ((Γ₁ : Multiset (MFormula M)) + Γ) ⇒ 𝒞 := by
  induction Γ₁ generalizing Γ with
  | nil => simp only [Multiset.coe_nil, Multiset.zero_add]; assumption
  | cons 𝒜 Γ' ih =>
    simp only [← Multiset.cons_coe, Multiset.cons_add]
    have h𝒜_weak : 𝖶 ∈ σ 𝒜.mode := h 𝒜 List.mem_cons_self
    have hΓ'_weak : ∀ x ∈ Γ', 𝖶 ∈ σ x.mode := fun x hx => h x (List.mem_cons_of_mem 𝒜 hx)
    apply Weakening h𝒜_weak
    exact ih hΓ'_weak 𝒟

/-- Weakening by a `Multiset` context `Γ₁` witnessed by `𝒟 : Γ₁ ⇒ 𝒜`. -/
def Weakening_antecedent [DecidableEq M] {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (hW : 𝖶 ∈ σ 𝒜.mode) (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : Γ₂ ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  have h_eq : (𝒟.getList : Multiset (MFormula M)) = Γ₁ := getList_eq 𝒟
  have h : ∀ x ∈ 𝒟.getList, 𝖶 ∈ σ x.mode := fun x hx =>
    σ.monotone (h_doi x (h_eq ▸ Multiset.mem_coe.mpr hx)) hW
  rw [← h_eq]
  exact Weakening' 𝒟.getList h ℰ

/-- Admissibility of generalized Contraction over `Multiset`. -/
def Contraction' {𝒞 : MFormula M} {Γ₂ : Multiset (MFormula M)}
  (Γ₁ : List (MFormula M)) (h : ∀ x ∈ Γ₁, 𝖢 ∈ σ x.mode)
  (𝒟 : (((Γ₁ + Γ₁ : Multiset (MFormula M)) + Γ₂) ⇒ 𝒞)) :
  ((Γ₁ : Multiset (MFormula M)) + Γ₂) ⇒ 𝒞 := by
  induction Γ₁ generalizing Γ₂ with
  | nil => simp only [Multiset.coe_nil, Multiset.zero_add] at 𝒟 ⊢; assumption
  | cons 𝒜 Γ' ih =>
    simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons] at 𝒟 ⊢
    have h𝒜_cont : 𝖢 ∈ σ 𝒜.mode := h 𝒜 List.mem_cons_self
    have hΓ'_cont : ∀ x ∈ Γ', 𝖢 ∈ σ x.mode := fun x hx => h x (List.mem_cons_of_mem 𝒜 hx)
    apply Contraction h𝒜_cont
    simp only [Multiset.coe_add, ← Multiset.add_cons] at 𝒟 ⊢
    exact ih hΓ'_cont 𝒟

/-- Contraction of a duplicated `Multiset` context `Γ₁` witnessed by `𝒟 : Γ₁ ⇒ 𝒜`. -/
def Contraction_antecedent [DecidableEq M] {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (hC : 𝖢 ∈ σ 𝒜.mode) (𝒟 : Γ₁ ⇒ 𝒜)
  (ℰ : ((Γ₁ + Γ₁) + Γ₂) ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  have h_eq : (𝒟.getList : Multiset (MFormula M)) = Γ₁ := getList_eq 𝒟
  have h : ∀ x ∈ 𝒟.getList, 𝖢 ∈ σ x.mode := fun x hx =>
    σ.monotone (h_doi x (h_eq ▸ Multiset.mem_coe.mpr hx)) hC
  rw [← h_eq] at ℰ ⊢
  exact Contraction' 𝒟.getList h ℰ

/-- Every `Identity` rule in `𝒟` is applied only to an atomic proposition. -/
@[simp]
def isAtomic_Id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → Prop
  | .Identity (𝒜 := 𝒜) => 𝒜.formula.isAtomic
  | .Zero_L (zero := _) _
  | .Top_R (top := _) _
  | .One_R (one := _)
    => True
  | .Weakening _ 𝒟 | .Contraction _ 𝒟
  | .Plus_R_1 (plus := _) 𝒟 | .Plus_R_2 (plus := _) 𝒟
  | .With_L_1 (with_ := _) 𝒟 | .With_L_2 (with_ := _) 𝒟
  | .Tensor_L (tensor := _) 𝒟
  | .One_L (one := _) 𝒟
  | .Imp_R (imp := _) 𝒟
  | .Down_L (down := _) 𝒟 | .Down_R (down := _) _ 𝒟
  | .Up_L (up := _) _ 𝒟 | .Up_R (up := _) 𝒟
    => 𝒟.isAtomic_Id
  | .Plus_L (plus := _) 𝒟₁ 𝒟₂
  | .With_R (with_ := _) 𝒟₁ 𝒟₂
  | .Tensor_R (tensor := _) _ _ 𝒟₁ 𝒟₂
  | .Imp_L (imp := _) _ _ _ 𝒟₁ 𝒟₂
    => 𝒟₁.isAtomic_Id ∧ 𝒟₂.isAtomic_Id

end Derivation

inductive SubDerivation : MDerivation M → MDerivation M → Prop where
| weakening {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} (h : 𝖶 ∈ σ 𝒜.mode) (𝒟 : Γ ⇒ 𝒞) :
  SubDerivation ⟨Γ, 𝒞, 𝒟⟩ ⟨𝒜 ::ₘ Γ, 𝒞, .Weakening h 𝒟⟩
| contraction {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} (h : 𝖢 ∈ σ 𝒜.mode)
  (𝒟 : (𝒜 ::ₘ 𝒜 ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨𝒜 ::ₘ 𝒜 ::ₘ Γ, 𝒞, 𝒟⟩ ⟨𝒜 ::ₘ Γ, 𝒞, .Contraction h 𝒟⟩
| plus_L_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟₁ : (⟨m, A⟩ ::ₘ Γ) ⇒ 𝒞) (𝒟₂ : (⟨m, B⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, A⟩ ::ₘ Γ, 𝒞, 𝒟₁⟩ ⟨⟨m, A.Plus B⟩ ::ₘ Γ, 𝒞, .Plus_L (plus := plus) 𝒟₁ 𝒟₂⟩
| plus_L_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟₁ : (⟨m, A⟩ ::ₘ Γ) ⇒ 𝒞) (𝒟₂ : (⟨m, B⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, B⟩ ::ₘ Γ, 𝒞, 𝒟₂⟩ ⟨⟨m, A.Plus B⟩ ::ₘ Γ, 𝒞, .Plus_L (plus := plus) 𝒟₁ 𝒟₂⟩
| plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : Γ ⇒ ⟨m, A⟩) :
  SubDerivation ⟨Γ, ⟨m, A⟩, 𝒟⟩ ⟨Γ, ⟨m, A.Plus B⟩, .Plus_R_1 (plus := plus) 𝒟⟩
| plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, B⟩, 𝒟⟩ ⟨Γ, ⟨m, A.Plus B⟩, .Plus_R_2 (plus := plus) 𝒟⟩
| with_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟 : (⟨m, A⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, A⟩ ::ₘ Γ, 𝒞, 𝒟⟩ ⟨⟨m, A.With B⟩ ::ₘ Γ, 𝒞, .With_L_1 (with_ := with_) 𝒟⟩
| with_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟 : (⟨m, B⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, B⟩ ::ₘ Γ, 𝒞, 𝒟⟩ ⟨⟨m, A.With B⟩ ::ₘ Γ, 𝒞, .With_L_2 (with_ := with_) 𝒟⟩
| with_R_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟₁ : Γ ⇒ ⟨m, A⟩) (𝒟₂ : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, A⟩, 𝒟₁⟩ ⟨Γ, ⟨m, A.With B⟩, .With_R (with_ := with_) 𝒟₁ 𝒟₂⟩
| with_R_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟₁ : Γ ⇒ ⟨m, A⟩) (𝒟₂ : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, B⟩, 𝒟₂⟩ ⟨Γ, ⟨m, A.With B⟩, .With_R (with_ := with_) 𝒟₁ 𝒟₂⟩
| tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟 : (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ, 𝒞, 𝒟⟩
    ⟨⟨m, A.Tensor B⟩ ::ₘ Γ, 𝒞, .Tensor_L (tensor := tensor) 𝒟⟩
| tensor_R_1 {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  (Φ₁ Φ₂ : Multiset (MFormula M)) (𝒟₁ : Φ₁ ⇒ ⟨m, A⟩) (𝒟₂ : Φ₂ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Φ₁, ⟨m, A⟩, 𝒟₁⟩
    ⟨Φ₁ + Φ₂, ⟨m, A.Tensor B⟩, .Tensor_R (tensor := tensor) Φ₁ Φ₂ 𝒟₁ 𝒟₂⟩
| tensor_R_2 {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  (Φ₁ Φ₂ : Multiset (MFormula M)) (𝒟₁ : Φ₁ ⇒ ⟨m, A⟩) (𝒟₂ : Φ₂ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Φ₂, ⟨m, B⟩, 𝒟₂⟩
    ⟨Φ₁ + Φ₂, ⟨m, A.Tensor B⟩, .Tensor_R (tensor := tensor) Φ₁ Φ₂ 𝒟₁ 𝒟₂⟩
| one_L {m : M} [one : Allow (𝒪 m).one] {𝒞 : MFormula M} {Γ : Multiset (MFormula M)}
  (𝒟 : Γ ⇒ 𝒞) :
  SubDerivation ⟨Γ, 𝒞, 𝒟⟩ ⟨⟨m, One⟩ ::ₘ Γ, 𝒞, .One_L (one := one) 𝒟⟩
| imp_L_1 {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {𝒞 : MFormula M}
  (Φ₁ Φ₂ : Multiset (MFormula M)) (side : Φ₁ ≥ₘ m)
  (𝒟₁ : Φ₁ ⇒ ⟨m, A⟩) (𝒟₂ : (⟨m, B⟩ ::ₘ Φ₂) ⇒ 𝒞) :
  SubDerivation ⟨Φ₁, ⟨m, A⟩, 𝒟₁⟩
    ⟨⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂), 𝒞, .Imp_L (imp := imp) Φ₁ Φ₂ side 𝒟₁ 𝒟₂⟩
| imp_L_2 {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {𝒞 : MFormula M}
  (Φ₁ Φ₂ : Multiset (MFormula M)) (side : Φ₁ ≥ₘ m)
  (𝒟₁ : Φ₁ ⇒ ⟨m, A⟩) (𝒟₂ : (⟨m, B⟩ ::ₘ Φ₂) ⇒ 𝒞) :
  SubDerivation ⟨⟨m, B⟩ ::ₘ Φ₂, 𝒞, 𝒟₂⟩
    ⟨⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂), 𝒞, .Imp_L (imp := imp) Φ₁ Φ₂ side 𝒟₁ 𝒟₂⟩
| imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : (⟨m, A⟩ ::ₘ Γ) ⇒ ⟨m, B⟩) :
  SubDerivation ⟨⟨m, A⟩ ::ₘ Γ, ⟨m, B⟩, 𝒟⟩ ⟨Γ, ⟨m, A.Imp B⟩, .Imp_R (imp := imp) 𝒟⟩
| down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (𝒟 : (⟨l, A⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨l, A⟩ ::ₘ Γ, 𝒞, 𝒟⟩ ⟨⟨m, Down h A⟩ ::ₘ Γ, 𝒞, .Down_L (down := down) 𝒟⟩
| down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Multiset (MFormula M)} (side : Γ ≥ₘ l) (𝒟 : Γ ⇒ ⟨l, A⟩) :
  SubDerivation ⟨Γ, ⟨l, A⟩, 𝒟⟩ ⟨Γ, ⟨m, Down h A⟩, .Down_R (down := down) side 𝒟⟩
| up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (side : l ≥ 𝒞.mode) (𝒟 : (⟨l, A⟩ ::ₘ Γ) ⇒ 𝒞) :
  SubDerivation ⟨⟨l, A⟩ ::ₘ Γ, 𝒞, 𝒟⟩ ⟨⟨m, Up h A⟩ ::ₘ Γ, 𝒞, .Up_L (up := up) side 𝒟⟩
| up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {Γ : Multiset (MFormula M)}
  (𝒟 : Γ ⇒ ⟨l, A⟩) :
  SubDerivation ⟨Γ, ⟨l, A⟩, 𝒟⟩ ⟨Γ, ⟨m, Up h A⟩, .Up_R (up := up) 𝒟⟩

infix:50 " ≺ᴰᴱ " => SubDerivation
scoped infix:50 " ≺ᴰ " => SubDerivation

/-- Reflexive-transitive closure of `SubDerivation`
(`d₁` is a subderivation of `d₂`, possibly equal). -/
infix:50 " ≼ᴰᴱ " => Relation.ReflTransGen SubDerivation
scoped infix:50 " ≼ᴰ " => Relation.ReflTransGen SubDerivation

namespace SubDerivation

private def holdsOnPremises (P : MDerivation M → Prop) :
  MDerivation M → Prop
| ⟨_, _, .Identity⟩
| ⟨_, _, .Zero_L (zero := _) _⟩
| ⟨_, _, .Top_R (top := _) _⟩
| ⟨_, _, .One_R (one := _)⟩
  => True
| ⟨_, _, .Weakening _ 𝒟⟩
| ⟨_, _, .Contraction _ 𝒟⟩
| ⟨_, _, .Plus_R_1 (plus := _) 𝒟⟩
| ⟨_, _, .Plus_R_2 (plus := _) 𝒟⟩
| ⟨_, _, .With_L_1 (with_ := _) 𝒟⟩
| ⟨_, _, .With_L_2 (with_ := _) 𝒟⟩
| ⟨_, _, .Tensor_L (tensor := _) 𝒟⟩
| ⟨_, _, .One_L (one := _) 𝒟⟩
| ⟨_, _, .Imp_R (imp := _) 𝒟⟩
| ⟨_, _, .Down_L (down := _) 𝒟⟩
| ⟨_, _, .Down_R (down := _) _ 𝒟⟩
| ⟨_, _, .Up_L (up := _) _ 𝒟⟩
| ⟨_, _, .Up_R (up := _) 𝒟⟩
  => P ⟨_, _, 𝒟⟩
| ⟨_, _, .Plus_L (plus := _) 𝒟₁ 𝒟₂⟩
| ⟨_, _, .With_R (with_ := _) 𝒟₁ 𝒟₂⟩
| ⟨_, _, .Tensor_R (tensor := _) _ _ 𝒟₁ 𝒟₂⟩
| ⟨_, _, .Imp_L (imp := _) _ _ _ 𝒟₁ 𝒟₂⟩
  => P ⟨_, _, 𝒟₁⟩ ∧ P ⟨_, _, 𝒟₂⟩

private lemma of_holdsOnPremises
  {P : MDerivation M → Prop} {𝒟' 𝒟 : MDerivation M}
  (h : 𝒟' ≺ᴰ 𝒟) (h𝒟 : holdsOnPremises P 𝒟) : P 𝒟' := by
  cases h <;>
  dsimp only [holdsOnPremises] at h𝒟 <;>
  first | exact h𝒟 | exact h𝒟.1 | exact h𝒟.2

lemma acc
  {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (𝒟 : Γ ⇒ 𝒞) :
  Acc SubDerivation ⟨Γ, 𝒞, 𝒟⟩ := by
  induction 𝒟 <;>
  constructor <;>
  intro _ h <;>
  refine h.of_holdsOnPremises ?_ <;>
  dsimp only [holdsOnPremises] <;>
  first | assumption | constructor <;> assumption

lemma wf :
  WellFounded (SubDerivation (M := M)) :=
  ⟨fun ⟨_, _, 𝒟⟩ => acc 𝒟⟩

instance instWF :
  WellFoundedRelation (MDerivation M) where
  rel := SubDerivation
  wf := wf

end SubDerivation

/-- Sequent derivation for ADJE with cut over `Multiset`. -/
inductive Derivation' :
Multiset (MFormula M) → MFormula M → Type where
/- Identity -/
| Identity {𝒜 : MFormula M} :
  Derivation' {𝒜} 𝒜
/- Structural -/
| Weakening {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝖶 ∈ σ 𝒜.mode) → Derivation' Γ 𝒞 → Derivation' (𝒜 ::ₘ Γ) 𝒞
| Contraction {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  (h : 𝖢 ∈ σ 𝒜.mode) → Derivation' (𝒜 ::ₘ 𝒜 ::ₘ Γ) 𝒞 → Derivation' (𝒜 ::ₘ Γ) 𝒞
/- Plus and Zero (NOTE: Γ : List (MFormula M) and explicit for Zero_L) -/
| Plus_L {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation' (⟨m, A⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, B⟩ ::ₘ Γ) 𝒞 →
  Derivation' (⟨m, A.Plus B⟩ ::ₘ Γ) 𝒞
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation' Γ ⟨m, A⟩ → Derivation' Γ ⟨m, A.Plus B⟩
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation' Γ ⟨m, B⟩ → Derivation' Γ ⟨m, A.Plus B⟩
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {𝒞 : MFormula M} (Γ : List (MFormula M)) :
  Derivation' (⟨m, Zero⟩ ::ₘ Γ) 𝒞
-- no Zero_R
/- With and Top (NOTE: Γ : List (MFormula M) and explicit for Top_R) -/
| With_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation' (⟨m, A⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, A.With B⟩ ::ₘ Γ) 𝒞
| With_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation' (⟨m, B⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, A.With B⟩ ::ₘ Γ) 𝒞
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation' Γ ⟨m, A⟩ → Derivation' Γ ⟨m, B⟩ → Derivation' Γ ⟨m, A.With B⟩
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] (Γ : List (MFormula M)) :
  Derivation' Γ ⟨m, Top⟩
/- Tensor and One -/
| Tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation' (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, A.Tensor B⟩ ::ₘ Γ) 𝒞
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  Derivation' Φ₁ ⟨m, A⟩ → Derivation' Φ₂ ⟨m, B⟩ → Derivation' (Φ₁ + Φ₂) ⟨m, A.Tensor B⟩
| One_L {m : M} [one : Allow (𝒪 m).one] {𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
  Derivation' Γ 𝒞 → Derivation' (⟨m, One⟩ ::ₘ Γ) 𝒞
| One_R {m : M} [one : Allow (𝒪 m).one] :
  Derivation' 0 ⟨m, One⟩
/- Imp -/
| Imp_L {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {𝒞 : MFormula M}
  (Φ₁ Φ₂ : Multiset (MFormula M)) :
  (side : Φ₁ ≥ₘ m) → Derivation' Φ₁ ⟨m, A⟩ → Derivation' (⟨m, B⟩ ::ₘ Φ₂) 𝒞 →
  Derivation' (⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂)) 𝒞
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Multiset (MFormula M)} :
  Derivation' (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩ → Derivation' Γ ⟨m, A.Imp B⟩
/- Shift -/
| Down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  Derivation' (⟨l, A⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, Down h A⟩ ::ₘ Γ) 𝒞
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  (side : Γ ≥ₘ l) → Derivation' Γ ⟨l, A⟩ → Derivation' Γ ⟨m, Down h A⟩
| Up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} :
  (side : l ≥ 𝒞.mode) → Derivation' (⟨l, A⟩ ::ₘ Γ) 𝒞 → Derivation' (⟨m, Up h A⟩ ::ₘ Γ) 𝒞
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : Multiset (MFormula M)} :
  Derivation' Γ ⟨l, A⟩ → Derivation' Γ ⟨m, Up h A⟩
/- Cut -/
| Cut {𝒜 𝒞 : MFormula M} (Γ₁ Γ₂ : Multiset (MFormula M)) :
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) → (h_mk : 𝒜.mode ≥ 𝒞.mode) →
  Derivation' Γ₁ 𝒜 → Derivation' (𝒜 ::ₘ Γ₂) 𝒞 → Derivation' (Γ₁ + Γ₂) 𝒞

infix:45 " ⇒ᴱᶜᵘᵗ " => Derivation'
scoped infix:45 " ⇒ᶜᵘᵗ " => Derivation'

/-- Provability in cut-free ADJE (`Γ ⊢ 𝒞`): Declaration of Independence (`Γ ≥ₘ 𝒞.mode`)
together with a cut-free derivation `Γ ⇒ 𝒞`. -/
def Provable (Γ : Multiset (MFormula M)) (𝒞 : MFormula M) : Prop :=
  Γ ≥ₘ 𝒞.mode ∧ Nonempty (Γ ⇒ 𝒞)

infix:45 " ⊢ᴱ " => Provable
scoped infix:45 " ⊢ " => Provable

/-- Provability in ADJE with cut (`Γ ⊢ᶜᵘᵗ 𝒞`): Declaration of Independence (`Γ ≥ₘ 𝒞.mode`)
together with a derivation `Γ ⇒ᶜᵘᵗ 𝒞`. -/
def Provable' (Γ : Multiset (MFormula M)) (𝒞 : MFormula M) : Prop :=
  Γ ≥ₘ 𝒞.mode ∧ Nonempty (Γ ⇒ᶜᵘᵗ 𝒞)

infix:45 " ⊢ᴱᶜᵘᵗ " => Provable'
scoped infix:45 " ⊢ᶜᵘᵗ " => Provable'

end ADJE
