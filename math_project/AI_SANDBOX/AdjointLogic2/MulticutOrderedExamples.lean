import AI_SANDBOX.AdjointLogic2.MulticutOrdered
import AI_SANDBOX.AdjointLogic2.Examples

/-!
# Running cut elimination with ordered contexts

Examples of `Ordered.cutElim` in linear logic with `!` (the modes `LU` of
`AdjointLogic.Examples`). The checks are run by the compiled code (`#guard`).
-/

namespace AdjointLogic

open Ordered LU

/-- The total order `L < U` used for sorting. -/
instance : ModeOrder LU :=
  .ofInjective (fun | L => 0 | U => 1) (by intro a b; cases a <;> cases b <;> simp)

namespace Ordered.DerivO

/-- The rules of a derivation, as an S-expression. -/
def pretty {M : Type} [AdjointModes M] {c i : Bool} :
    {Ψ : Ctx M} → {k : M} → {C : Prp k} → DerivO c i Ψ k C → String
  | _, _, _, .idAtom _ => "idAtom"
  | _, _, _, .id _ _ => "id"
  | _, _, _, .cut _ _ _ d e => s!"(cut {d.pretty} {e.pretty})"
  | _, _, _, .weaken _ d => s!"(W {d.pretty})"
  | _, _, _, .contract _ d => s!"(C {d.pretty})"
  | _, _, _, .plusR₁ d => s!"(⊕R₁ {d.pretty})"
  | _, _, _, .plusR₂ d => s!"(⊕R₂ {d.pretty})"
  | _, _, _, .plusL d e => s!"(⊕L {d.pretty} {e.pretty})"
  | _, _, _, .zeroL => "0L"
  | _, _, _, .ampR d e => s!"(&R {d.pretty} {e.pretty})"
  | _, _, _, .ampL₁ d => s!"(&L₁ {d.pretty})"
  | _, _, _, .ampL₂ d => s!"(&L₂ {d.pretty})"
  | _, _, _, .topR => "⊤R"
  | _, _, _, .tensorR d e => s!"(⊗R {d.pretty} {e.pretty})"
  | _, _, _, .tensorL d => s!"(⊗L {d.pretty})"
  | _, _, _, .lolliR d => s!"(⊸R {d.pretty})"
  | _, _, _, .lolliL _ d e => s!"(⊸L {d.pretty} {e.pretty})"
  | _, _, _, .oneR => "1R"
  | _, _, _, .oneL d => s!"(1L {d.pretty})"
  | _, _, _, .downR _ d => s!"(↓R {d.pretty})"
  | _, _, _, .downL d => s!"(↓L {d.pretty})"
  | _, _, _, .upR d => s!"(↑R {d.pretty})"
  | _, _, _, .upL _ d => s!"(↑L {d.pretty})"

end Ordered.DerivO

namespace OrderedExamples

/-- An atomic proposition `a` at the linear mode. -/
def a : Prp L := .atom 0

/-- An atomic proposition `b` at the linear mode. -/
def b : Prp L := .atom 1

/-! ### Sorting contexts -/

-- The sorted list does not depend on how the context is written.
#guard Ctx.toSortedList ({⟨L, b⟩, ⟨L, a⟩} : Ctx LU) = [⟨L, a⟩, ⟨L, b⟩]
#guard Ctx.toSortedList ({⟨L, a⟩, ⟨L, b⟩} : Ctx LU) = [⟨L, a⟩, ⟨L, b⟩]
-- Hypotheses are sorted by mode first, then by connective; duplicates are kept.
#guard Ctx.toSortedList ({⟨U, .up L_le_U a⟩, ⟨L, a ⊗ b⟩, ⟨L, b⟩, ⟨L, b⟩} : Ctx LU) =
  [⟨L, b⟩, ⟨L, b⟩, ⟨L, a ⊗ b⟩, ⟨U, .up L_le_U a⟩]

/-! ### Cut elimination -/

/-- `!a ⊢ !a ⊗ !a` -/
def dup : ({⟨L, bang a⟩} : Ctx LU) ⊢ᴼ (bang a ⊗ bang a) :=
  have d : ({⟨U, .up L_le_U a⟩} : Ctx LU) ⊢ᴼ bang a := .downR (by simp) (.id rfl _)
  .downL (.contract (by simp [σ_U]) ((DerivO.tensorR d d).cast (by ctx_eq)))

/-- `!a ⊗ !a ⊢ a ⊗ a` -/
def der2 : ({⟨L, bang a ⊗ bang a⟩} : Ctx LU) ⊢ᴼ (a ⊗ a) :=
  .tensorL ((DerivO.tensorR (Ψ₁ := {⟨L, bang a⟩}) (Ψ₂ := {⟨L, bang a⟩})
    (.downL (.upL le_rfl (.idAtom 0))) (.downL (.upL le_rfl (.idAtom 0)))).cast (by ctx_eq))

/-- `!a ⊢ a ⊗ a`, by a cut on `!a ⊗ !a`. -/
def bangCut : ({⟨L, bang a⟩} : Ctx LU) ⊢ᴼ (a ⊗ a) :=
  (DerivO.cut (Ψ₂ := 0) rfl (by simp) le_rfl dup (der2.cast (by simp))).cast (by simp)

#guard (cutElim bangCut).pretty == "(↓L (C (⊗R (↑L idAtom) (↑L idAtom))))"

/-- The unrestricted propositions `↑a` and `↑b`. -/
def ua : Prp U := .up L_le_U a
@[inherit_doc ua] def ub : Prp U := .up L_le_U b

/-- `↑a, ↑b ⊢ 1`, by a cut on `↑⊤` which is then weakened. The whole context `↑a, ↑b` of the
left premise has to be weakened, although the derivation `⊤R` does not list it. -/
def weakenCut : ({⟨U, ub⟩, ⟨U, ua⟩} : Ctx LU) ⊢ᴼ (𝟏 : Prp L) :=
  (DerivO.cut (Ψ₁ := {⟨U, ub⟩, ⟨U, ua⟩}) (Ψ₂ := 0) (A := Prp.up L_le_U ⊤ₐ) rfl
    (by simp) L_le_U (.upR .topR) (.weaken (by simp [σ_U]) .oneR)).cast (by simp)

#guard (cutElim weakenCut).cuts == 0
#guard (cutElim weakenCut).pretty == "(W (W 1R))"

/-- `0, a ⊢ a ⊗ ⊤`, by a cut on `a` whose left premise is `0L`. -/
def zeroCut : ({⟨L, 𝟎⟩, ⟨L, a⟩} : Ctx LU) ⊢ᴼ (a ⊗ ⊤ₐ) :=
  (DerivO.cut (Ψ₁ := {⟨L, 𝟎⟩}) (Ψ₂ := {⟨L, a⟩}) (A := a) rfl (by simp) le_rfl
    (DerivO.zeroL (Ψ := 0))
    ((DerivO.tensorR (Ψ₂ := {⟨L, a⟩}) (.idAtom 0) .topR).cast (by ctx_eq))).cast (by ctx_eq)

#guard (cutElim zeroCut).pretty == "0L"

end OrderedExamples

end AdjointLogic
