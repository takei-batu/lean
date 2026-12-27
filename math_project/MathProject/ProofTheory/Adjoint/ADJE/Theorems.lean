import Mathlib.Logic.Relation
import MathProject.ProofTheory.Adjoint.ADJE.Multicut

/-!
# Main Theorems for ADJE

1. **Declaration of Independence** (`section declaration_of_independence`, depends only on `ADJE`):
   One-step preservation (`subDerivation_doi`) and bottom-up `DoI_Preservation`
   for cut-free derivations.

2. **Cut Elimination** (`section Cut_Elimination`, depends on `Multicut`):
   Admissibility of single cut (`Cut`), embedding (`cut_with`), cut elimination
   on derivations (`cut_free`), and equivalence of provability (`Cut_Elimination`:
   `Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).

3. **Identity Expansion** (`section Identity_Expansion`, depends only on `ADJE`):
   Formula-level atomic identity construction (`atomic_id`, `atomic_id_isAtomic_Id`),
   derivation-level identity expansion (`expand_id`, `expand_id_isAtomic_Id`),
   and Theorem 3 (`Identity_Expansion`).

4. **Subformula Property** (`section Subformula_Property`, depends only on `ADJE`):
   One-step preservation (`subDerivation_subFormula`) and `Subformula_Property`
   for cut-free derivations.
-/

namespace ADJE

open Multiset

/-- Reflexive-transitive closure of `SubFormula` (`φ` is a subformula of `ψ`, possibly equal). -/
infix:50 " ≼ᶠ " => Relation.ReflTransGen Formula.SubFormula

/-- Reflexive-transitive closure of `SubDerivation`
(`d₁` is a subderivation of `d₂`, possibly equal). -/
infix:50 " ≼ᴰᴱ " => Relation.ReflTransGen SubDerivation
scoped infix:50 " ≼ᴰ " => Relation.ReflTransGen SubDerivation

section declaration_of_independence

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]

/-- One-step bottom-up Declaration of Independence preservation:
if `d₁ ≺ᴰ d₂` and the conclusion of `d₂` satisfies DoI, then so does `d₁`. -/
lemma subDerivation_doi {d₁ d₂ : MDerivation M} (h : d₁ ≺ᴰ d₂)
  (h_doi : d₂.antecedent ≥ₘ d₂.succedent.mode) : d₁.antecedent ≥ₘ d₁.succedent.mode := by
  cases h <;> dsimp only at h_doi ⊢
  case weakening => exact fun x hx => h_doi x (mem_cons_of_mem hx)
  case contraction =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact h_doi _ (mem_cons_self _ _)
    · exact h_doi x hx
  case plus_L_1 | plus_L_2 | with_L_1 | with_L_2 =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · exact h_doi x (mem_cons_of_mem hx)
  case plus_R_1 | plus_R_2 | with_R_1 | with_R_2 => exact h_doi
  case tensor_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · rcases mem_cons.mp hx with rfl | hx
      · have hm := h_doi _ (mem_cons_self _ _); exact hm
      · exact h_doi x (mem_cons_of_mem hx)
  case tensor_R_1 => exact fun x hx => h_doi x (mem_add.mpr (Or.inl hx))
  case tensor_R_2 => exact fun x hx => h_doi x (mem_add.mpr (Or.inr hx))
  case one_L => exact fun x hx => h_doi x (mem_cons_of_mem hx)
  case imp_L_1 => assumption
  case imp_L_2 =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _); exact hm
    · exact h_doi x (mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
  case imp_R =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact h_doi x hx
  case down_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · have hm := h_doi _ (mem_cons_self _ _)
      exact le_trans hm (by assumption)
    · exact h_doi x (mem_cons_of_mem hx)
  case down_R => assumption
  case up_L =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · assumption
    · exact h_doi x (mem_cons_of_mem hx)
  case up_R =>
    intro x hx
    exact le_trans (by assumption) (h_doi x hx)

/-- Bottom-up Declaration of Independence preservation for ADJE:
if the conclusion `Γ ⇒ 𝒞` satisfies `Γ ≥ₘ 𝒞.mode` (as required by `Γ ⊢ 𝒞`),
then every subderivation `⟨Γ', 𝒞', 𝒟'⟩ ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩` also satisfies `Γ' ≥ₘ 𝒞'.mode`. -/
theorem DoI_Preservation
    {Γ Γ' : Multiset (MFormula M)} {𝒞 𝒞' : MFormula M}
    {𝒟 : Γ ⇒ 𝒞} {𝒟' : Γ' ⇒ 𝒞'}
    (h_doi : Γ ≥ₘ 𝒞.mode)
    (h_sub : (⟨Γ', 𝒞', 𝒟'⟩ : MDerivation M) ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩) :
    Γ' ≥ₘ 𝒞'.mode := by
  suffices ∀ {d₁ d₂ : MDerivation M}, d₁ ≼ᴰ d₂ →
    d₂.antecedent ≥ₘ d₂.succedent.mode → d₁.antecedent ≥ₘ d₁.succedent.mode from
    this h_sub h_doi
  intro d₁ d₂ hsub
  induction hsub with
  | refl => exact id
  | tail _ hstep ih => exact fun h₂ => ih (subDerivation_doi hstep h₂)

end declaration_of_independence

section Cut_Elimination

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {Γ : Multiset (MFormula M)} {𝒞 : MFormula M}

/-- Admissibility of single cut (special case of `Multicut` at `n = 1`). -/
def Cut [DecidableEq M]
  {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (𝒜 ::ₘ Γ₂) ⇒ 𝒞)
  (h_doi : Γ₁ ≥ₘ 𝒜.mode) (h_mk : 𝒜.mode ≥ 𝒞.mode) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  Multicut (n := 1) h_doi h_mk mu_one rfl 𝒟 ℰ

/-- Embed a cut-free derivation into ADJE with cut. -/
def cut_with {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → (Γ ⇒ᶜᵘᵗ 𝒞)
  | .Identity => .Identity
  | .Weakening h 𝒟 => .Weakening h (cut_with 𝒟)
  | .Contraction h 𝒟 => .Contraction h (cut_with 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (cut_with 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (cut_with 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (cut_with 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (cut_with 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (cut_with 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (cut_with 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (cut_with 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (cut_with 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (cut_with 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (cut_with 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (cut_with 𝒟)

/-- Eliminate all cuts from a `Derivation'` using `Cut`. -/
def cut_free [DecidableEq M] {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} :
  (Γ ⇒ᶜᵘᵗ 𝒞) → (Γ ⇒ 𝒞)
  | .Identity => .Identity
  | .Weakening h 𝒟 => .Weakening h (cut_free 𝒟)
  | .Contraction h 𝒟 => .Contraction h (cut_free 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (cut_free 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (cut_free 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (cut_free 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (cut_free 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (cut_free 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (cut_free 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (cut_free 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (cut_free 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (cut_free 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (cut_free 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (cut_free 𝒟)
  | .Cut _ _ h_doi h_mk 𝒟 ℰ => Cut (cut_free 𝒟) (cut_free ℰ) h_doi h_mk

set_option linter.unusedDecidableInType false in
/-- Cut Elimination for ADJE (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).

`[DecidableEq M]` is kept intentionally so that `cut_free` / `Multicut` remain directly
`#eval`-computable without `Classical.decEq` or `Quot.out` (using decidable mode equality
for `Derivation.getList` and `splitReplicate`). -/
theorem Cut_Elimination [DecidableEq M] : (Γ ⊢ 𝒞) ↔ (Γ ⊢ᶜᵘᵗ 𝒞) := by
  constructor
  · intro ⟨h_doi, ⟨𝒟⟩⟩
    exact ⟨h_doi, ⟨cut_with 𝒟⟩⟩
  · intro ⟨h_doi, ⟨𝒟⟩⟩
    exact ⟨h_doi, ⟨cut_free 𝒟⟩⟩

end Cut_Elimination

section Identity_Expansion
open Derivation

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {Γ : Multiset (MFormula M)} {𝒞 : MFormula M}

/-! ### Step 1: Formula-level atomic identity (`{⟨m, A⟩} ⇒ ⟨m, A⟩`) -/

/-- Construct a cut-free derivation `{⟨m, A⟩} ⇒ ⟨m, A⟩` for any formula `A : Formula m`
using `Identity` only at atomic propositions. -/
def atomic_id {m : M} : (A : Formula m) → ({⟨m, A⟩} ⇒ ⟨m, A⟩)
  | .Atom (atom := _) _ => .Identity
  | .One (one := h) => .One_L (one := h) (.One_R (one := h))
  | .Zero (zero := h) => .Zero_L (zero := h) []
  | .Top (top := h) => .Top_R (top := h) [⟨m, .Top (top := h)⟩]
  | .Plus (plus := h) A B =>
    .Plus_L (plus := h)
      (.Plus_R_1 (plus := h) (atomic_id A))
      (.Plus_R_2 (plus := h) (atomic_id B))
  | .With (with_ := h) A B =>
    .With_R (with_ := h)
      (.With_L_1 (with_ := h) (atomic_id A))
      (.With_L_2 (with_ := h) (atomic_id B))
  | .Tensor (tensor := h) A B =>
    .Tensor_L (tensor := h)
      (.Tensor_R (tensor := h) {⟨m, A⟩} {⟨m, B⟩} (atomic_id A) (atomic_id B))
  | .Imp (imp := h) A B =>
    .Imp_R (imp := h)
      (cons_swap (⟨m, A.Imp B⟩ : MFormula M) ⟨m, A⟩ 0 ▸
        .Imp_L (imp := h) {⟨m, A⟩} 0
          (fun x hx => by simp only [mem_singleton] at hx; rw [hx])
          (atomic_id A) (atomic_id B))
  | .Down (down := hd) (l := l) hle A =>
    .Down_L (down := hd) (h := hle)
      (.Down_R (down := hd) (h := hle)
        (fun x hx => by simp only [cons_zero, mem_singleton] at hx; rw [hx])
        (atomic_id A))
  | .Up (up := hu) hle A =>
    .Up_R (up := hu) (h := hle) (.Up_L (up := hu) (h := hle) le_rfl (atomic_id A))

private lemma isAtomic_Id_cast {Γ₁ Γ₂ : Multiset (MFormula M)} {𝒞 : MFormula M}
  (h : Γ₁ = Γ₂) (𝒟 : Γ₁ ⇒ 𝒞) :
  (h ▸ 𝒟).isAtomic_Id ↔ 𝒟.isAtomic_Id := by
  subst h; rfl

/-- `atomic_id A` uses `Identity` only at atomic propositions. -/
lemma atomic_id_isAtomic_Id {m : M} (A : Formula m) :
  (atomic_id A).isAtomic_Id := by
  induction A <;>
  simp only [atomic_id, isAtomic_Id, Formula.isAtomic, cons_zero, and_self, *]
  refine (isAtomic_Id_cast _ _).mpr ?_
  simp only [isAtomic_Id, cons_zero, and_self, *]

/-! ### Step 2: Derivation-level identity expansion (`(Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)`) -/

/-- Replace every `Identity` in a cut-free derivation with `atomic_id`. -/
def expand_id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → (Γ ⇒ 𝒞)
  | .Identity (𝒜 := 𝒜) => atomic_id 𝒜.formula
  | .Weakening h 𝒟 => .Weakening h (expand_id 𝒟)
  | .Contraction h 𝒟 => .Contraction h (expand_id 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (expand_id 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (expand_id 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (expand_id 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (expand_id 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (expand_id 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (expand_id 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (expand_id 𝒟₁) (expand_id 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (expand_id 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (expand_id 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (expand_id 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (expand_id 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (expand_id 𝒟)

/-- `expand_id 𝒟` uses `Identity` only at atomic propositions. -/
lemma expand_id_isAtomic_Id {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (𝒟 : Γ ⇒ 𝒞) :
  (expand_id 𝒟).isAtomic_Id := by
  induction 𝒟 <;> simp [expand_id, atomic_id_isAtomic_Id, *]

/-! ### Step 3: Main theorem -/

/-- Identity Expansion for cut-free ADJE (Theorem 3):
every provable sequent has a cut-free derivation using `Identity` only at atomic propositions. -/
theorem Identity_Expansion : (Γ ⊢ 𝒞) → ∃ 𝒟 : Γ ⇒ 𝒞, 𝒟.isAtomic_Id := by
  intro ⟨_, ⟨𝒟⟩⟩
  exact ⟨expand_id 𝒟, expand_id_isAtomic_Id 𝒟⟩

end Identity_Expansion

section Subformula_Property

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]

/-- One-step subformula preservation: every formula in the conclusion sequent of an immediate
subderivation `d₁ ≺ᴰ d₂` is a subformula of some formula in the conclusion sequent of `d₂`. -/
lemma subDerivation_subFormula {d₁ d₂ : MDerivation M} (h : d₁ ≺ᴰ d₂) :
  ∀ φ ∈ d₁.succedent ::ₘ d₁.antecedent, ∃ ψ ∈ d₂.succedent ::ₘ d₂.antecedent, φ ≼ᶠ ψ := by
  intro φ hφ
  cases h <;> dsimp only at hφ ⊢ <;> simp only [mem_cons] at hφ
  case weakening =>
    rcases hφ with rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case contraction =>
    rcases hφ with rfl | rfl | rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case plus_L_1 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.plus_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case plus_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.plus_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case plus_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.plus_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case plus_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.plus_right _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case with_L_1 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.with_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case with_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.with_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case with_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.with_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case with_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.with_right _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case tensor_L =>
    rcases hφ with rfl | rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.tensor_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.tensor_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case tensor_R_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.tensor_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case tensor_R_2 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.tensor_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case one_L =>
    rcases hφ with rfl | hφ <;> (refine ⟨_, ?_, .refl⟩; simp [*])
  case imp_L_1 =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.imp_left _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case imp_L_2 =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.imp_right _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case imp_R =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.imp_right _ _)⟩
    · exact ⟨_, mem_cons_self _ _, .single (.imp_left _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case down_L =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.down _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case down_R =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.down _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩
  case up_L =>
    rcases hφ with rfl | rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .refl⟩
    · exact ⟨_, mem_cons_of_mem (mem_cons_self _ _), .single (.up _ _)⟩
    · refine ⟨_, ?_, .refl⟩; simp [hφ]
  case up_R =>
    rcases hφ with rfl | hφ
    · exact ⟨_, mem_cons_self _ _, .single (.up _ _)⟩
    · exact ⟨_, mem_cons_of_mem hφ, .refl⟩

/-- Subformula Property for cut-free ADJE:
every formula occurring in any subderivation of `𝒟 : Γ ⇒ 𝒞` is a subformula of
some formula in the conclusion sequent `Γ ⇒ 𝒞`. -/
theorem Subformula_Property
    {Γ Γ' : Multiset (MFormula M)} {𝒞 𝒞' : MFormula M}
    {𝒟 : Γ ⇒ 𝒞} {𝒟' : Γ' ⇒ 𝒞'}
    (h : (⟨Γ', 𝒞', 𝒟'⟩ : MDerivation M) ≼ᴰ ⟨Γ, 𝒞, 𝒟⟩) :
    ∀ φ ∈ 𝒞' ::ₘ Γ', ∃ ψ ∈ 𝒞 ::ₘ Γ, φ ≼ᶠ ψ := by
  suffices ∀ {d₁ d₂ : MDerivation M}, d₁ ≼ᴰ d₂ →
    ∀ φ ∈ d₁.succedent ::ₘ d₁.antecedent, ∃ ψ ∈ d₂.succedent ::ₘ d₂.antecedent, φ ≼ᶠ ψ from
    this h
  intro d₁ d₂ hsub
  induction hsub with
  | refl =>
    intro φ hφ
    exact ⟨φ, hφ, .refl⟩
  | tail _ hstep ih =>
    intro φ hφ
    rcases ih φ hφ with ⟨χ, hχ, hφχ⟩
    rcases subDerivation_subFormula hstep χ hχ with ⟨ψ, hψ, hχψ⟩
    exact ⟨ψ, hψ, hφχ.trans hχψ⟩

end Subformula_Property

end ADJE
