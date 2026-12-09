import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Hom.Basic

/-!
# Structural Label and Mode
-/

/- Structural Label W and C -/
inductive StLabel where
  | W -- Weakening
  | C -- Contraction
deriving DecidableEq, Repr

/- Enter \weak for 𝖶 and \cont for 𝖢 -/
notation "𝖶" => StLabel.W
notation "𝖢" => StLabel.C

/- σ : M → {{}, {W}, {C}, {W,C}} -/
class HasSigma (M : Type) [Preorder M] where
  sigma : M →o Finset StLabel
abbrev σ {M : Type} [Preorder M] [HasSigma M] : M →o Finset StLabel := HasSigma.sigma

structure OpSet where
  atom : Bool := false
  imp : Bool := false
  tensor : Bool := false
  one : Bool := false
  plus : Bool := false
  zero : Bool := false
  with_ : Bool := false
  top : Bool := false
  up : Bool := false
  down : Bool := false
deriving DecidableEq, Repr

class HasOperator (M : Type) [Preorder M] where
  operator : M → OpSet
abbrev 𝒪 {M : Type} [Preorder M] [HasOperator M] : M → OpSet := HasOperator.operator

class Allow (b : outParam Bool) : Prop where
  ok : b = true

instance : Allow true := ⟨rfl⟩

/- LNL Mode
  - `L`: Linear mode
  - `U`: Unrestricted / Non-linear mode
  with the preorder `L ≤ U`.
-/
inductive LNLMode where
  | L : LNLMode
  | U : LNLMode
deriving DecidableEq, Repr

namespace LNLMode

def LNLOrder : LNLMode → LNLMode → Prop := fun m k =>
  match m, k with
  | L, L => True
  | L, U => True
  | U, L => False
  | U, U => True

instance : LE LNLMode where
  le := LNLOrder

instance : Preorder LNLMode where
  le_refl := by
    intro x
    cases x <;> trivial
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> trivial

theorem L_le_U : LNLMode.L ≤ LNLMode.U := by trivial

instance : HasSigma LNLMode where
  sigma := {
    toFun
    | .L => ∅
    | .U => {𝖶, 𝖢}
    monotone' := by
      intro a b h
      cases a <;> cases b
      · exact Finset.Subset.refl ∅
      · exact Finset.empty_subset {𝖶, 𝖢}
      · contradiction
      · exact Finset.Subset.refl {𝖶, 𝖢}
  }

instance : HasOperator LNLMode where
  operator := fun m =>
  match m with
  | .L => {
      atom := true,
      imp := true,
      tensor := true,
      one := true,
      plus := true,
      zero := true,
      with_ := true,
      top := true,
      down := true,
    }
  | .U => { up := true }

instance : ToString LNLMode where
  toString
  | .L => "L"
  | .U => "U"

end LNLMode

/- test -/
section Test

open LNLMode StLabel

#eval 𝖶

#check σ L
#check σ U

#eval 𝖶 ∈ σ L
#eval 𝖢 ∈ σ L
#eval 𝖶 ∈ σ U
#eval 𝖢 ∈ σ U

example : σ L ⊆ σ U := σ.monotone LNLMode.L_le_U

example {M : Type} [Preorder M] [HasSigma M] {m k : M} (h : m ≤ k) :
  σ m ⊆ σ k :=
  σ.monotone h

#check 𝒪 L
#check 𝒪 U

#eval (𝒪 L).imp
#eval (𝒪 L).down
#eval (𝒪 U).down
#eval (𝒪 U).imp

example : (𝒪 L).imp = true := rfl
example : (𝒪 L).up = false := rfl
example : (𝒪 U).up = true := rfl
example : (𝒪 U).imp = false := rfl

example : Allow (𝒪 L).imp := inferInstance
example : Allow (𝒪 U).up := inferInstance

example : True := by
  fail_if_success exact (inferInstance : Allow (𝒪 U).imp)
  trivial

private def testAllow {M : Type} [Preorder M] [HasOperator M] (m : M) [Allow (𝒪 m).imp] : Bool :=
  (𝒪 m).imp

#eval testAllow L

example {M : Type} [Preorder M] [HasOperator M] (m : M) [Allow (𝒪 m).imp] : Allow (𝒪 m).imp :=
  inferInstance

example {M : Type} [Preorder M] [HasOperator M] (m : M) [Allow (𝒪 m).imp] : (𝒪 m).imp = true :=
  Allow.ok

end Test
