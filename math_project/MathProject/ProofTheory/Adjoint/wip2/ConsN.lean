import MathProject.ProofTheory.Adjoint.Context

/-!
# ConsN

`ConsN n φ Γ₂ Γ` represents placing `n` copies of `φ` into `Γ₂` to form `Γ`:
- `weakening`   (`n = 0`): no `φ` inserted (`Γ = Γ₂`)
- `principal`   (`n + 1`): head is one of the `n + 1` copies of `φ`
- `commutative` (`n`)    : head is a formula `ψ` from `Γ₂`
-/

namespace Context

variable {M : Type} [Preorder M] [HasOperator M]

inductive ConsN : Nat → MFormula M → Context (MFormula M) → Context (MFormula M) → Type where
| weakening {φ : MFormula M} {Γ : Context (MFormula M)} :
  ConsN 0 φ Γ Γ
| principal {n : Nat} {φ : MFormula M} {Γ₂ Γ : Context (MFormula M)} :
  ConsN n φ Γ₂ Γ → ConsN (n + 1) φ Γ₂ (φ ::ᶜ Γ)
| commutative {n : Nat} {φ ψ : MFormula M} {Γ₂ Γ : Context (MFormula M)} :
  ConsN n φ Γ₂ Γ → ConsN n φ (ψ ::ᶜ Γ₂) (ψ ::ᶜ Γ)

end Context

-- =============================================================================
-- Tests
-- =============================================================================

section Test

open Formula LNLMode Context

private abbrev atomP : MFormula LNLMode := ⟨L, .Atom "p"⟩
private abbrev atomQ : MFormula LNLMode := ⟨L, .Atom "q"⟩

private def testAll {M : Type} [Preorder M] [HasOperator M]
  {n : Nat} {φ : MFormula M} {Γ₂ Γ : Context (MFormula M)} :
  ConsN n φ Γ₂ Γ → String
| .weakening => "weakening"
| .principal _ => "principal"
| .commutative _ => "commutative"

private def testSucc {M : Type} [Preorder M] [HasOperator M]
  {n : Nat} {φ ψ : MFormula M} {Γ₂ Γ : Context (MFormula M)} :
  ConsN (n + 1) φ Γ₂ (ψ ::ᶜ Γ) → String
| .principal _ => "principal"
| .commutative _ => "commutative"

private def cWeak : ConsN 0 atomP ctx[atomQ] ctx[atomQ] :=
  .weakening

private def cPrin : ConsN 1 atomP ctx[atomQ] ctx[atomP, atomQ] :=
  .principal .weakening

private def cComm : ConsN 1 atomP ctx[atomQ] ctx[atomQ, atomP] :=
  .commutative (.principal .weakening)

private def cCommSame : ConsN 1 atomP ctx[atomP, atomQ] ctx[atomP, atomP, atomQ] :=
  .commutative (.principal .weakening)

#eval testAll cWeak
-- "weakening"
#eval testSucc cPrin
-- "principal"
#eval testSucc cComm
-- "commutative"
#eval testSucc cCommSame
-- "commutative"

end Test
