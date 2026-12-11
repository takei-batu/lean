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
