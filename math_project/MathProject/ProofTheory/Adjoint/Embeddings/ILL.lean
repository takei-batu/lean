import MathProject.ProofTheory.Adjoint.Mode

/-!
# Intuitionistic Linear Logic Mode (`ILLMode`)

Concrete two-mode instance with `L ≤ U`:
- `L`: Linear mode (`σ L = ∅`, all connectives except `up`)
- `U`: Unrestricted / Exponential mode (`σ U = {𝖶, 𝖢}`, only `up`, yielding `!A = ↓↑A`)
-/

inductive ILLMode where
  | L : ILLMode
  | U : ILLMode
deriving DecidableEq, Repr

namespace ILLMode

def ILLOrder : ILLMode → ILLMode → Prop := fun m k =>
  match m, k with
  | L, L => True
  | L, U => True
  | U, L => False
  | U, U => True

instance : LE ILLMode where
  le := ILLOrder

instance : Preorder ILLMode where
  le_refl := by
    intro x
    cases x <;> trivial
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> trivial

lemma L_le_U : ILLMode.L ≤ ILLMode.U := by trivial

instance : HasSigma ILLMode where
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

instance : HasOperator ILLMode where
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

derive_allow ILLMode

instance : ToString ILLMode where
  toString
  | .L => "L"
  | .U => "U"

end ILLMode

/- test -/
section Test

open ILLMode StLabel

#eval 𝖶

#check σ L
#check σ U

#eval 𝖶 ∈ σ L
#eval 𝖢 ∈ σ L
#eval 𝖶 ∈ σ U
#eval 𝖢 ∈ σ U

example : σ L ⊆ σ U := σ.monotone ILLMode.L_le_U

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
