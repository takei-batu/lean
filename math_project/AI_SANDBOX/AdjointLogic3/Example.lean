import AI_SANDBOX.AdjointLogic3.CutElim

/-!
# Examples: running cut elimination

Two modes `false` (linear, `L`) and `true` (unrestricted, `U`) with `L ≤ U`.
-/

open Formula

namespace AdjointIkadai.Example

/-- two modes: `false` = linear L, `true` = unrestricted U, with L ≤ U -/
instance : HasSigma Bool where
  sigma := ⟨fun b => if b then {𝖶, 𝖢} else ∅, by
    intro a b h; cases a <;> cases b <;> simp_all <;> exact absurd h (by decide)⟩
instance : HasOperator Bool where
  operator _ := { atom := true, imp := true, tensor := true, one := true, plus := true,
                  zero := true, with_ := true, top := true, up := true, down := true }

abbrev a : Formula (M := Bool) false := .Atom "a"
abbrev 𝒶 : MFormula Bool := ⟨false, a⟩

/-- `a ⊢ a ⊗ 1`, then a cut against an identity on `a ⊗ 1`. -/
def D₀ : Deriv true [𝒶] ⟨false, .Tensor a .One⟩ :=
  .exch (by simp [Formula.DoI]) (.tensorR (Γ₁ := [𝒶]) (Γ₂ := []) (.id 𝒶) .oneR)
def D : Deriv true ([𝒶] ++ []) ⟨false, .Tensor a .One⟩ :=
  .cut rfl (by simp [Formula.DoI]) le_rfl D₀ (.id _)
/-- `u ⊢ ↓u ⊗ ↓u` using contraction at the unrestricted mode. -/
abbrev u : Formula (M := Bool) true := .Atom "u"
def D₂ : Deriv true [⟨true, u⟩] ⟨false, .Tensor (.Down (by decide) u) (.Down (by decide) u)⟩ :=
  .contract (by decide) (.tensorR (Γ₁ := [⟨true, u⟩]) (Γ₂ := [⟨true, u⟩])
     (.downR _ (by simp [Formula.DoI]) (.id _)) (.downR _ (by simp [Formula.DoI]) (.id _)))
/-- the previous derivation, behind a cut against an identity on `u`. -/
def D₃ : Deriv true [⟨true, u⟩] ⟨false, .Tensor (.Down (by decide) u) (.Down (by decide) u)⟩ :=
  .exch (by simp [Formula.DoI]) (.cut (Γ₁ := [⟨true, u⟩]) (Γ₂ := []) rfl (by simp [Formula.DoI]) (by decide) (.id _) D₂)

#eval (D.size, (cutElim D).size)
#eval ((D₃).size, (cutElim D₃).size)
#print axioms cutElim

end AdjointIkadai.Example
