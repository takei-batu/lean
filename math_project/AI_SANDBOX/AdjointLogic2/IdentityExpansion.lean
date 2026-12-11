import AI_SANDBOX.AdjointLogic2.ADJE

/-!
# Identity expansion for ADJᴱ (Theorem 3)

If `Ψ ⊢ᴱ Aₘ`, then there is a derivation of `Ψ ⊢ Aₘ` using identity rules only at atomic
propositions, which is cut-free if the original derivation is.
In our encoding: `Deriv c true Ψ k A → Deriv c false Ψ k A`.
-/

universe u

namespace AdjointLogic

variable {M : Type u} [AdjointModes M]

namespace Deriv

/-- For every proposition `Aₘ` there is a cut-free proof of `Aₘ ⊢ Aₘ` using identities only
at atomic propositions (by induction on `Aₘ`). -/
theorem idExpand {c : Bool} : ∀ {m : M} (A : Prp m), Deriv c false {⟨m, A⟩} m A
  | _, .atom n => .idAtom n
  | m, .lolli A B => by
    refine .lolliR ((Deriv.lolliL (Ψ₁ := {⟨m, A⟩}) (Ψ₂ := 0) (by simp) (idExpand A)
      (idExpand B)).cast (by ctx_eq))
  | m, .tensor A B =>
    .tensorL ((Deriv.tensorR (idExpand A) (idExpand B)).cast (by ctx_eq))
  | _, .one => .oneL .oneR
  | m, .plus A B =>
    .plusL (Deriv.plusR₁ (idExpand A)) (Deriv.plusR₂ (idExpand B))
  | _, .zero => .zeroL
  | m, .amp A B =>
    .ampR (.ampL₁ (idExpand A)) (.ampL₂ (idExpand B))
  | _, .top => .topR
  | _, .up h A => .upR (.upL le_rfl (idExpand A))
  | _, .down h A => .downL (.downR (by simp) (idExpand A))

/-- **Theorem 3 (Identity expansion).** -/
theorem identityExpansion {c : Bool} {Ψ : Ctx M} {k : M} {C : Prp k}
    (d : Deriv c true Ψ k C) : Deriv c false Ψ k C :=
  d.map (fun A _ => idExpand A) (fun hc => .cut hc)

end Deriv

end AdjointLogic
