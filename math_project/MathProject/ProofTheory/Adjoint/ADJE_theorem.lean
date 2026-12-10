import MathProject.ProofTheory.Adjoint.Multicut

/-!
# Cut Elimination for ADJE

Admissibility of single cut (`Cut`), embedding (`cut_with`), cut elimination
on derivations (`cut_free`), and equivalence of provability (`Cut_Elimination`:
`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).
-/

open scoped Multiset

section Cut_Elimination

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {Γ : Multiset (MFormula M)} {𝒞 : MFormula M}

/-- Admissibility of single cut (special case of `Multicut` at `n = 1`). -/
def Cut [DecidableEq M]
  {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (𝒜 ::ₘ Γ₂) ⇒ 𝒞) :
  (Γ₁ + Γ₂) ⇒ 𝒞 :=
  Multicut (n := 1) h_doi h_mk mu_one rfl 𝒟 ℰ

/-- Embed a cut-free derivation into ADJE with cut. -/
def cut_with {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : (Γ ⇒ 𝒞) → (Γ ⇒ᶜᵘᵗ 𝒞)
  | .Identity => .Identity
  | .Weakening h 𝒟 => .Weakening h (cut_with 𝒟)
  | .Contraction h 𝒟 => .Contraction h (cut_with 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (cut_with 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (cut_with 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (cut_with 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (cut_with 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (cut_with 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (cut_with 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (cut_with 𝒟₁) (cut_with 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (cut_with 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (cut_with 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (cut_with 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (cut_with 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (cut_with 𝒟)

/-- Eliminate all cuts from a `Derivation'` using `Cut`. -/
def cut_free [DecidableEq M] {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} :
  (Γ ⇒ᶜᵘᵗ 𝒞) → (Γ ⇒ 𝒞)
  | .Identity => .Identity
  | .Weakening h 𝒟 => .Weakening h (cut_free 𝒟)
  | .Contraction h 𝒟 => .Contraction h (cut_free 𝒟)
  | .Plus_L (plus := h) 𝒟₁ 𝒟₂ => .Plus_L (plus := h) (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Plus_R_1 (plus := h) 𝒟 => .Plus_R_1 (plus := h) (cut_free 𝒟)
  | .Plus_R_2 (plus := h) 𝒟 => .Plus_R_2 (plus := h) (cut_free 𝒟)
  | .Zero_L (zero := h) Γ => .Zero_L (zero := h) Γ
  | .With_L_1 (with_ := h) 𝒟 => .With_L_1 (with_ := h) (cut_free 𝒟)
  | .With_L_2 (with_ := h) 𝒟 => .With_L_2 (with_ := h) (cut_free 𝒟)
  | .With_R (with_ := h) 𝒟₁ 𝒟₂ => .With_R (with_ := h) (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Top_R (top := h) Γ => .Top_R (top := h) Γ
  | .Tensor_L (tensor := h) 𝒟 => .Tensor_L (tensor := h) (cut_free 𝒟)
  | .Tensor_R (tensor := h) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    .Tensor_R (tensor := h) Φ₁ Φ₂ (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .One_L (one := h) 𝒟 => .One_L (one := h) (cut_free 𝒟)
  | .One_R (one := h) => .One_R (one := h)
  | .Imp_L (imp := h) Φ₁ Φ₂ side 𝒟₁ 𝒟₂ =>
    .Imp_L (imp := h) Φ₁ Φ₂ side (cut_free 𝒟₁) (cut_free 𝒟₂)
  | .Imp_R (imp := h) 𝒟 => .Imp_R (imp := h) (cut_free 𝒟)
  | .Down_L (down := hd) 𝒟 => .Down_L (down := hd) (cut_free 𝒟)
  | .Down_R (down := hd) side 𝒟 => .Down_R (down := hd) side (cut_free 𝒟)
  | .Up_L (up := hu) side 𝒟 => .Up_L (up := hu) side (cut_free 𝒟)
  | .Up_R (up := hu) 𝒟 => .Up_R (up := hu) (cut_free 𝒟)
  | .Cut _ _ h_doi h_mk 𝒟 ℰ => Cut h_doi h_mk (cut_free 𝒟) (cut_free ℰ)

set_option linter.unusedDecidableInType false in
/-- Cut Elimination for ADJE (`Γ ⊢ 𝒞 ↔ Γ ⊢ᶜᵘᵗ 𝒞`).

`[DecidableEq M]` is kept intentionally so that the theorem remains fully constructive
(without `Classical.choice`), matching `cut_free` / `Multicut` which need decidable mode
equality for `Derivation.getList` and `splitReplicate`. -/
theorem Cut_Elimination [DecidableEq M] : (Γ ⊢ 𝒞) ↔ (Γ ⊢ᶜᵘᵗ 𝒞) := by
  constructor
  · intro ⟨𝒟⟩
    exact ⟨cut_with 𝒟⟩
  · intro ⟨𝒟⟩
    exact ⟨cut_free 𝒟⟩

end Cut_Elimination
