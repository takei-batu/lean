import AI_SANDBOX.AdjointLogic3.CutElimMS

/-!
# Examples: running cut elimination for the multiset version

Two modes `false` (linear, `L`) and `true` (unrestricted, `U`) with `L ≤ U`.
-/

open Formula

namespace AdjointIkadai.ExampleMS

/-- `σ(L) = ∅`, `σ(U) = {W, C}` -/
instance : HasSigma Bool where
  sigma := ⟨fun b => if b then {𝖶, 𝖢} else ∅, by
    intro a b h; cases a <;> cases b <;> simp_all <;> exact absurd h (by decide)⟩
/-- every connective is allowed at every mode -/
instance : HasOperator Bool where
  operator _ := { atom := true, imp := true, tensor := true, one := true, plus := true,
                  zero := true, with_ := true, top := true, up := true, down := true }

abbrev a : Formula (M := Bool) false := .Atom "a"
abbrev 𝒶 : MFormula Bool := ⟨false, a⟩
abbrev u : Formula (M := Bool) true := .Atom "u"
abbrev 𝓊 : MFormula Bool := ⟨true, u⟩

/-- `a ⊢ a ⊗ 1`, then a cut against an identity on `a ⊗ 1`. -/
def D : MS.Deriv true ({𝒶} + 0) ⟨false, .Tensor a .One⟩ :=
  .cut rfl (by simp [MS.DoI]) le_rfl ((MS.Deriv.tensorR (.id 𝒶) .oneR).cast (by simp)) (.id _)

/-- `u ⊢ ↓u ⊗ ↓u` using contraction at the unrestricted mode. -/
def D₂ : MS.Deriv true {𝓊} ⟨false, .Tensor (.Down (by decide) u) (.Down (by decide) u)⟩ :=
  .contract (by decide) ((MS.Deriv.tensorR (.downR _ (by simp [MS.DoI]) (.id 𝓊))
     (.downR _ (by simp [MS.DoI]) (.id 𝓊))).cast (by simp))
/-- the previous derivation, behind a cut against an identity on `u`. -/
def D₃ : MS.Deriv true {𝓊} ⟨false, .Tensor (.Down (by decide) u) (.Down (by decide) u)⟩ :=
  (MS.Deriv.cut (Γ₂ := 0) rfl (by simp [MS.DoI]) (by decide) (.id _) D₂).cast (by simp)

/-- `a ⊢ ⊤`, by a cut on `⊤` at the unrestricted mode, which is weakened away. -/
def D₄ : MS.Deriv true {𝒶} ⟨false, .Top⟩ :=
  (MS.Deriv.cut (𝒜 := ⟨true, .Top⟩) (Γ₂ := {𝒶}) rfl (by simp [MS.DoI]) (by decide) (.topR [])
    ((MS.Deriv.weaken (𝒜 := ⟨true, .Top⟩) (by decide) (.topR [𝒶])).cast (by simp))).cast (by simp)

#eval ((D.size, (MS.cutElim D).size), (D₃.size, (MS.cutElim D₃).size), (D₄.size, (MS.cutElim D₄).size))
#eval (MS.cutElim D₃).ctx.length
#print axioms MS.cutElim

end AdjointIkadai.ExampleMS
