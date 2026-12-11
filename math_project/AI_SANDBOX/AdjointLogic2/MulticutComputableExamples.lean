import AI_SANDBOX.AdjointLogic2.MulticutComputable
import AI_SANDBOX.AdjointLogic2.Examples

/-!
# Running cut elimination

Examples of `Computable.cutElim` on derivations in linear logic with `!`
(the modes `LU` of `AdjointLogic.Examples`). The checks are run by the compiled code
(`#guard`).
-/

namespace AdjointLogic

open Computable LU

namespace Computable.DerivT

/-- The rules of a derivation, as an S-expression. -/
def pretty {M : Type} [AdjointModes M] {c i : Bool} :
    {Ψ : Ctx M} → {k : M} → {C : Prp k} → DerivT c i Ψ k C → String
  | _, _, _, .idAtom _ => "idAtom"
  | _, _, _, .id _ _ => "id"
  | _, _, _, .cut _ _ _ d e => s!"(cut {d.pretty} {e.pretty})"
  | _, _, _, .weaken _ d => s!"(W {d.pretty})"
  | _, _, _, .contract _ d => s!"(C {d.pretty})"
  | _, _, _, .plusR₁ d => s!"(⊕R₁ {d.pretty})"
  | _, _, _, .plusR₂ d => s!"(⊕R₂ {d.pretty})"
  | _, _, _, .plusL d e => s!"(⊕L {d.pretty} {e.pretty})"
  | _, _, _, .zeroL _ => "0L"
  | _, _, _, .ampR d e => s!"(&R {d.pretty} {e.pretty})"
  | _, _, _, .ampL₁ d => s!"(&L₁ {d.pretty})"
  | _, _, _, .ampL₂ d => s!"(&L₂ {d.pretty})"
  | _, _, _, .topR _ => "⊤R"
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

end Computable.DerivT

namespace ComputableExamples

/-- An atomic proposition `a` at the linear mode. -/
def a : Prp L := .atom 0

/-- `!a ⊢ !a ⊗ !a` -/
def dup : ({⟨L, bang a⟩} : Ctx LU) ⊢ᵀ (bang a ⊗ bang a) :=
  have d : ({⟨U, .up L_le_U a⟩} : Ctx LU) ⊢ᵀ bang a := .downR (by simp) (.id rfl _)
  .downL (.contract (by simp [σ_U]) ((DerivT.tensorR d d).cast (by ctx_eq)))

/-- `!a ⊗ !a ⊢ a ⊗ a` -/
def der2 : ({⟨L, bang a ⊗ bang a⟩} : Ctx LU) ⊢ᵀ (a ⊗ a) :=
  .tensorL ((DerivT.tensorR (Ψ₁ := {⟨L, bang a⟩}) (Ψ₂ := {⟨L, bang a⟩})
    (.downL (.upL le_rfl (.idAtom 0))) (.downL (.upL le_rfl (.idAtom 0)))).cast (by ctx_eq))

/-- `!a ⊢ a ⊗ a`, by a cut on `!a ⊗ !a`. -/
def bangCut : ({⟨L, bang a⟩} : Ctx LU) ⊢ᵀ (a ⊗ a) :=
  (DerivT.cut (Ψ₂ := 0) rfl (by simp) le_rfl dup (der2.cast (by simp))).cast (by simp)

#guard bangCut.pretty ==
  "(cut (↓L (C (⊗R (↓R id) (↓R id)))) (⊗L (⊗R (↓L (↑L idAtom)) (↓L (↑L idAtom)))))"
#guard (cutElim bangCut).pretty == "(↓L (C (⊗R (↑L idAtom) (↑L idAtom))))"

/-- `· ⊢ a ⊸ a` -/
def idImp : (0 : Ctx LU) ⊢ᵀ (a ⊸ a) := .lolliR (DerivT.idAtom 0)

/-- `a ⊸ a, a ⊢ a` -/
def app : ({⟨L, a ⊸ a⟩, ⟨L, a⟩} : Ctx LU) ⊢ᵀ a :=
  DerivT.lolliL (Ψ₁ := {⟨L, a⟩}) (Ψ₂ := 0) (by simp) (.idAtom 0) (DerivT.idAtom 0)

/-- `a ⊢ a`, by a cut on `a ⊸ a` (a principal case of `⊸`). -/
def lolliCut : ({⟨L, a⟩} : Ctx LU) ⊢ᵀ a :=
  (DerivT.cut (Ψ₂ := {⟨L, a⟩}) rfl (by simp) le_rfl idImp app).cast (by simp)

/-- `a ⊢ a`, by a cut between two derivations that contain cuts. -/
def nestedCut : ({⟨L, a⟩} : Ctx LU) ⊢ᵀ a :=
  (DerivT.cut (Ψ₂ := 0) rfl (by simp) le_rfl lolliCut lolliCut).cast (by simp)

#guard (cutElim lolliCut).pretty == "idAtom"
#guard nestedCut.cuts == 3
#guard (cutElim nestedCut).pretty == "idAtom"

/-- `a ⊢ a`, by a cut on `a & ⊤` (a principal case of `&`). -/
def topCut : ({⟨L, a⟩} : Ctx LU) ⊢ᵀ a :=
  (DerivT.cut (Ψ₂ := 0) (A := a &ₐ ⊤ₐ) rfl (by simp) le_rfl
    (.ampR (.idAtom 0) (.topR (.single _))) (.ampL₁ (DerivT.idAtom 0))).cast (by simp [a])

/-- `0, a ⊢ a ⊗ ⊤`, by a cut on `a` whose left premise is `0L`. -/
def zeroCut : ({⟨L, 𝟎⟩, ⟨L, a⟩} : Ctx LU) ⊢ᵀ (a ⊗ ⊤ₐ) :=
  (DerivT.cut (Ψ₁ := {⟨L, 𝟎⟩}) (Ψ₂ := {⟨L, a⟩}) (A := a) rfl (by simp) le_rfl
    (DerivT.zeroL (Ψ := 0) ⟨[], rfl⟩)
    ((DerivT.tensorR (.idAtom 0) (.topR (.single ⟨L, a⟩))).cast (by ctx_eq))).cast (by ctx_eq)

/-- `a, a ⊢ ⊤`, by a cut on `a` whose right premise is `⊤R`. -/
def topRightCut : ({⟨L, a⟩, ⟨L, a⟩} : Ctx LU) ⊢ᵀ (⊤ₐ : Prp L) :=
  (DerivT.cut (Ψ₁ := {⟨L, a⟩}) (Ψ₂ := {⟨L, a⟩}) (A := a) rfl (by simp) le_rfl
    (.idAtom 0) (.topR ((CtxList.single _).cons _))).cast (by ctx_eq)

#guard (cutElim topCut).pretty == "idAtom"
#guard (cutElim zeroCut).pretty == "0L"
#guard (cutElim zeroCut).ctx.1.length == 2
#guard (cutElim topRightCut).pretty == "⊤R"
#guard (cutElim topRightCut).ctx.1.length == 2

end ComputableExamples

end AdjointLogic
