import MathProject.ProofTheory.Adjoint.ADJE.Theorems
import MathProject.ProofTheory.Adjoint.Embeddings.LNL

/-! example of ADJE -/

open ADJE
open scoped Multiset

section Test

open Multiset Formula LNLMode Derivation

/-- `A ⊕ B ⊢ A ⊕ B` -/
example (A B : Formula L) : {⟨L, A.Plus B⟩} ⇒ ⟨L, A.Plus B⟩ := by
  apply Identity

/-- `A ⊕ B ⊢ B ⊕ A` -/
example (A B : Formula L) : {⟨L, A.Plus B⟩} ⇒ ⟨L, B.Plus A⟩ := by
  apply Plus_L
  · apply Plus_R_2; apply Identity
  · apply Plus_R_1; apply Identity

/-- `A ⊗ B ⊢ B ⊗ A` -/
example (A B : Formula L) : {⟨L, A.Tensor B⟩} ⇒ ⟨L, B.Tensor A⟩ := by
  apply Tensor_L
  rw [Multiset.cons_swap]
  refine Tensor_R (m := L) {⟨L, B⟩} {⟨L, A⟩} ?_ ?_
  · apply Identity
  · apply Identity

/-- `A, A ⊸ B ⊢ B` -/
example (A B : Formula L) : {⟨L, A⟩, ⟨L, A.Imp B⟩} ⇒ ⟨L, B⟩ := by
  rw [Multiset.pair_comm]
  refine Imp_L (m := L) {⟨L, A⟩} 0 ?_ ?_ ?_
  · intro x hx; simp only [mem_singleton] at hx; rw [hx]
  · apply Identity
  · apply Identity

/-- `⊢ A ⊸ B ⊸ (A ⊗ B)` -/
example (A B : Formula L) : 0 ⇒ ⟨L, A.Imp (B.Imp (A.Tensor B))⟩ := by
  apply Imp_R; apply Imp_R
  rw [Multiset.cons_swap]
  refine Tensor_R (m := L) {⟨L, A⟩} {⟨L, B⟩} ?_ ?_
  · apply Identity
  · apply Identity

/-- `↑A : U ⊢ A ⊗ A : L` -/
example (A : Formula L) : {⟨U, Up L_le_U A⟩} ⇒ ⟨L, A.Tensor A⟩ := by
  refine Contraction (𝒜 := ⟨U, Up L_le_U A⟩) ?_ ?_
  · dsimp; decide
  · refine Tensor_R (m := L) {⟨U, Up L_le_U A⟩} {⟨U, Up L_le_U A⟩} ?_ ?_
    · apply Up_L
      · exact le_rfl
      · apply Identity
    · apply Up_L
      · exact le_rfl
      · apply Identity

/-- `A : U, B : L ⊢ B` -/
example (A : Formula U) (B : Formula L) : {⟨U, A⟩, ⟨L, B⟩} ⇒ ⟨L, B⟩ := by
  refine Weakening (𝒜 := ⟨U, A⟩) ?_ ?_
  · dsimp; decide
  · apply Identity

/-- `↓A ⊢ ↓A` -/
example (A : Formula U) : {⟨L, Down L_le_U A⟩} ⇒ ⟨L, Down L_le_U A⟩ := by
  apply Down_L
  apply Down_R
  · intro x hx; simp only [cons_zero, mem_singleton] at hx; rw [hx]
  · apply Identity

-- =============================================================================
-- `getList` Evaluation Test
-- =============================================================================

private def pL : Formula L := .Atom "p"
private def qL : Formula L := .Atom "q"
private def rL : Formula L := .Atom "r"
private def impL : Formula L := pL.Imp qL

#eval pL
#eval impL
#eval pL.Imp qL = qL.Imp pL

private def exPlusN : Formula L := .Plus_n [pL, qL, rL]
#eval exPlusN

private def exWithN : Formula L := .With_n [pL, qL, rL]
#eval exWithN

private def testCount {m : LNLMode} (φ : Formula m) : Nat :=
  match φ with
  | .Atom (atom := _) _ | .One (one := _) | .Zero (zero := _) | .Top (top := _) => 1
  | .Imp (imp := _) A B | .Tensor (tensor := _) A B
  | .Plus (plus := _) A B | .With (with_ := _) A B => testCount A + testCount B + 1
  | .Up (up := _) _ A | .Down (down := _) _ A => testCount A + 1
termination_by (⟨m, φ⟩ : MFormula LNLMode)
decreasing_by
  all_goals constructor

#eval testCount impL
#eval testCount exPlusN

/-- `↑r, p ⊗ (q ⊕ r) ⊢ ((p ⊗ q) ⊕ (p ⊗ r)) & ⊤` -/
private def ex_dist_top :
  ({⟨U, Up L_le_U rL⟩, ⟨L, pL.Tensor (qL.Plus rL)⟩} : Multiset (MFormula LNLMode)) ⇒
    ⟨L, ((pL.Tensor qL).Plus (pL.Tensor rL)).With Top⟩ := by
  apply With_R
  · refine Weakening (𝒜 := ⟨U, Up L_le_U rL⟩) ?_ ?_
    · dsimp; decide
    · apply Tensor_L
      rw [Multiset.cons_swap]
      apply Plus_L
      · apply Plus_R_1
        rw [Multiset.cons_swap]
        refine Tensor_R (m := L) {⟨L, pL⟩} {⟨L, qL⟩} ?_ ?_
        · apply Identity
        · apply Identity
      · apply Plus_R_2
        rw [Multiset.cons_swap]
        refine Tensor_R (m := L) {⟨L, pL⟩} {⟨L, rL⟩} ?_ ?_
        · apply Identity
        · apply Identity
  · exact Top_R (m := L) [⟨U, Up L_le_U rL⟩, ⟨L, pL.Tensor (qL.Plus rL)⟩]

#eval ex_dist_top.getList
-- [↑ r : (L→U), p ⊗ (q ⊕ r) : L]

/-- `0 ⊕ p ⊢ p` (`Zero_L` as left unit of `⊕`) -/
private def ex_zero_unit :
  ({⟨L, Plus Zero pL⟩} : Multiset (MFormula LNLMode)) ⇒ ⟨L, pL⟩ := by
  apply Plus_L
  · exact Zero_L (m := L) []
  · apply Identity

#eval ex_zero_unit.getList
-- [0 ⊕ p : L]

/-- `p ⊢ ⊤ & p` (`Top_R` as left unit of `&`) -/
private def ex_top_unit :
  ({⟨L, pL⟩} : Multiset (MFormula LNLMode)) ⇒ ⟨L, With .Top pL⟩ := by
  apply With_R
  · exact Top_R (m := L) [⟨L, pL⟩]
  · apply Identity

#eval ex_top_unit.getList
-- [p : L]

end Test

-- =============================================================================
-- Cut & Cut Elimination Examples (`Derivation'`, `cut_free`, `Cut_Elimination`)
-- =============================================================================

section CutTest

open Multiset Formula LNLMode Derivation'

/-- Linear cut on `p ⊕ q`: `p ⊢ p ⊕ q` and `p ⊕ q ⊢ q ⊕ p` give `p ⊢ q ⊕ p`. -/
private def ex_cut_plus :
  ({⟨L, pL⟩} : Multiset (MFormula LNLMode)) ⇒ᶜᵘᵗ ⟨L, qL.Plus pL⟩ := by
  rw [← Multiset.add_zero ({⟨L, pL⟩} : Multiset (MFormula LNLMode))]
  refine Cut (𝒜 := ⟨L, pL.Plus qL⟩) (𝒞 := ⟨L, qL.Plus pL⟩) {⟨L, pL⟩} 0 ?_ le_rfl ?_ ?_
  · intro x _; cases x.1 <;> trivial
  · exact Plus_R_1 Identity
  · exact Plus_L (Plus_R_2 Identity) (Plus_R_1 Identity)

#eval (cut_free ex_cut_plus).getList
-- [p : L]

/-- Linear cut on `p ⊗ q`: `p, q ⊢ p ⊗ q` and `p ⊗ q ⊢ q ⊗ p` give `p, q ⊢ q ⊗ p`. -/
private def ex_cut_tensor :
  ({⟨L, pL⟩, ⟨L, qL⟩} : Multiset (MFormula LNLMode)) ⇒ᶜᵘᵗ ⟨L, qL.Tensor pL⟩ := by
  rw [← Multiset.add_zero ({⟨L, pL⟩, ⟨L, qL⟩} : Multiset (MFormula LNLMode))]
  refine Cut (𝒜 := ⟨L, pL.Tensor qL⟩) (𝒞 := ⟨L, qL.Tensor pL⟩) {⟨L, pL⟩, ⟨L, qL⟩} 0 ?_ le_rfl ?_ ?_
  · intro x _; cases x.1 <;> trivial
  · exact Tensor_R (m := L) {⟨L, pL⟩} {⟨L, qL⟩} Identity Identity
  · apply Tensor_L
    rw [Multiset.cons_swap]
    exact Tensor_R (m := L) {⟨L, qL⟩} {⟨L, pL⟩} Identity Identity

#eval (cut_free ex_cut_tensor).getList
-- [q : L, p : L]

/-- Shift cut on `↑(p ⊸ p) : U` with `Contraction` (exercises `Multicut` at `n = 2`
and `splitReplicate` on `Tensor_R`): `⊢ (p ⊸ p) ⊗ (p ⊸ p)`. -/
private def ex_cut_shift :
  (0 : Multiset (MFormula LNLMode)) ⇒ᶜᵘᵗ ⟨L, (pL.Imp pL).Tensor (pL.Imp pL)⟩ := by
  rw [← Multiset.add_zero (0 : Multiset _)]
  refine Cut (𝒜 := ⟨U, Up L_le_U (pL.Imp pL)⟩) 0 0 ?_ L_le_U ?_ ?_
  · intro x hx; exact absurd hx (notMem_zero x)
  · exact Up_R (Imp_R Identity)
  · refine Contraction (𝒜 := ⟨U, Up L_le_U (pL.Imp pL)⟩) (by dsimp; decide) ?_
    refine Tensor_R (m := L) {⟨U, Up L_le_U (pL.Imp pL)⟩} {⟨U, Up L_le_U (pL.Imp pL)⟩} ?_ ?_
    · exact Up_L le_rfl Identity
    · exact Up_L le_rfl Identity

#eval (cut_free ex_cut_shift).getList
-- []

/-- Cut-free provability via `Cut_Elimination`: `p ⊢ q ⊕ p`. -/
example : ({⟨L, pL⟩} : Multiset (MFormula LNLMode)) ⊢ ⟨L, qL.Plus pL⟩ :=
  Cut_Elimination.mpr ⟨by intro x _; cases x.1 <;> trivial, ⟨ex_cut_plus⟩⟩

end CutTest
