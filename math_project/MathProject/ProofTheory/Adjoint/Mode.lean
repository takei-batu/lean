import Lean.Elab.Command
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

/-- Proof that a mode enables a given connective (`b = true`).

Intentionally does **not** mark `b` as `outParam`: if `b` were an `outParam`,
Lean's typeclass search would ignore `b` during lookup, causing multiple local
`Allow` hypotheses (e.g. `[Allow (𝒪 l).down]` and `[Allow (𝒪 m).up]`) to shadow
each other in abstract theorems.

For concrete `HasOperator` models, use `derive_allow <ModeType>` below. -/
class Allow (b : Bool) : Prop where
  ok : b = true

instance : Allow true := ⟨rfl⟩

/-- Automatically registers `Allow` instances for a concrete inductive mode type.

### Why this command exists
`Allow` deliberately avoids `outParam` (see `Allow`'s docstring) so that abstract
theorems with multiple `Allow` hypotheses work without shadowing. As a trade-off,
Lean's typeclass search (`SynthInstance`) runs at `instances` transparency and
does **not** unfold `match` expressions inside a concrete `HasOperator` instance
to reduce `(𝒪 L).imp` to `true`, so `instance : Allow true` alone cannot fire.

### What `derive_allow M` does
Given an inductive mode type `M` with a `HasOperator M` instance already in scope,
`derive_allow M` inspects every nullary constructor `c` of `M` and every field
`<op>` of `OpSet`. Whenever `(𝒪 c).<op>` reduces to `true`, it generates:
```lean
instance instAllow_<c>_<op> : Allow (OpSet.<op> (𝒪 c)) := ⟨rfl⟩
```
Disabled operators (`false`) are skipped. Every generated instance is a pure
`⟨rfl⟩` proof, so this command has zero effect on `#print axioms` or `#eval`.

### Usage
Place `derive_allow <ModeType>` immediately after `instance : HasOperator <ModeType>`:
```lean
instance : HasOperator ILLMode where ...
derive_allow ILLMode
```
Note: Constructors taking parameters (e.g. `| sub (a : S)` in ISELL) are skipped;
for those, write a single polymorphic instance manually, such as:
```lean
instance (a : S) : Allow (𝒪 (ISELLMode.sub a)).up := ⟨rfl⟩
``` -/
elab "derive_allow " mIdent:ident : command => do
  let typeName ← Lean.Elab.Command.liftCoreM <|
    Lean.Elab.realizeGlobalConstNoOverloadWithInfo mIdent
  let env ← Lean.getEnv
  let some (.inductInfo iv) := env.find? typeName
    | Lean.throwError "derive_allow: `{typeName}` is not an inductive type"
  let fields : Array String :=
    #["atom", "imp", "tensor", "one", "plus", "zero", "with_", "top", "up", "down"]
  for ctor in iv.ctors do
    let some ctorInfo := env.find? ctor | continue
    if ctorInfo.type.isForall then continue
    let ctorStr := match ctor with | .str _ s => s | _ => toString ctor
    let ctorId := Lean.mkIdent (`_root_ ++ ctor)
    for field in fields do
      let projId := Lean.mkIdent (Lean.Name.str ``OpSet field)
      let isTrue ← Lean.Elab.Command.liftTermElabM do
        let e ← Lean.Elab.Term.elabTerm
          (← `(term| $projId (𝒪 $ctorId))) (some (Lean.mkConst ``Bool))
        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
        Lean.Meta.isDefEq e (Lean.mkConst ``Bool.true)
      if isTrue then
        let instId := Lean.mkIdentFrom mIdent (Lean.Name.mkSimple s!"instAllow_{ctorStr}_{field}")
        Lean.Elab.Command.elabCommand
          (← `(command| instance $instId:ident : Allow ($projId (𝒪 $ctorId)) := ⟨rfl⟩))
