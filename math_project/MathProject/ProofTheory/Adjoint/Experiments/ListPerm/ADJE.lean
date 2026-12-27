import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.Perm

/-!
# List-based ADJE Derivation (`ADJE`)

ADJE sequent calculus (all 21 rules) over `List (MFormula M) → MFormula M → Type`
using `[perm : AutoPerm ... Γ]` uniformly before `:`, with `Exchange` proved externally
(`def Exchange`), rule classifiers (`RuleKind`, `actsOnCut`), and structural subderivation
relation (`SubDerivation` / `≺ᵈ`).
-/

open Formula

variable {M : Type} [Preorder M]

/-- Sequent derivation for ADJE over `List` using `[perm : AutoPerm ... Γ]` uniformly. -/
inductive Derivation [HasSigma M] [HasOperator M] :
List (MFormula M) → MFormula M → Type where
/- Identity -/
| Identity {A : MFormula M} {Γ : List (MFormula M)} [perm : AutoPerm [A] Γ] :
  Derivation Γ A
/- Structural -/
| Weakening {A C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (A :: Γ') Γ] :
  (h : 𝒲 ∈ σ A.1) → Derivation Γ' C → Derivation Γ C
| Contraction {A C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (A :: Γ') Γ] :
  (h : 𝒞 ∈ σ A.1) → Derivation (A :: A :: Γ') C → Derivation Γ C
/- Plus and Zero -/
| Plus_L {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.Plus B⟩ :: Γ') Γ] :
  Derivation (⟨m, A⟩ :: Γ') C → Derivation (⟨m, B⟩ :: Γ') C → Derivation Γ C
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : List (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : List (MFormula M)} :
  Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.Plus B⟩
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (⟨m, Zero⟩ :: Γ') Γ] :
  Derivation Γ C
-- no Zero_R
/- With and Top -/
| With_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ :: Γ') Γ] :
  Derivation (⟨m, A⟩ :: Γ') C → Derivation Γ C
| With_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ :: Γ') Γ] :
  Derivation (⟨m, B⟩ :: Γ') C → Derivation Γ C
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : List (MFormula M)} :
  Derivation Γ ⟨m, A⟩ → Derivation Γ ⟨m, B⟩ → Derivation Γ ⟨m, A.With B⟩
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] {Γ : List (MFormula M)} :
  Derivation Γ ⟨m, Top⟩
/- Tensor and One -/
| Tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.Tensor B⟩ :: Γ') Γ] :
  Derivation (⟨m, A⟩ :: ⟨m, B⟩ :: Γ') C → Derivation Γ C
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (Φ₁ ++ Φ₂) Γ] :
  Derivation Φ₁ ⟨m, A⟩ → Derivation Φ₂ ⟨m, B⟩ → Derivation Γ ⟨m, A.Tensor B⟩
| One_L {m : M} [one : Allow (𝒪 m).one] {C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (⟨m, One⟩ :: Γ') Γ] :
  Derivation Γ' C → Derivation Γ C
| One_R {m : M} [one : Allow (𝒪 m).one] {Γ : List (MFormula M)} [perm : AutoPerm [] Γ] :
  Derivation Γ ⟨m, One⟩
/- Imp -/
| Imp_L {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {C : MFormula M}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (⟨m, A.Imp B⟩ :: (Φ₁ ++ Φ₂)) Γ] :
  (side : Φ₁ ≥ₘ m) → Derivation Φ₁ ⟨m, A⟩ → Derivation (⟨m, B⟩ :: Φ₂) C → Derivation Γ C
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : List (MFormula M)} :
  Derivation (⟨m, A⟩ :: Γ) ⟨m, B⟩ → Derivation Γ ⟨m, A.Imp B⟩
/- Shift -/
| Down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, Down h A⟩ :: Γ') Γ] :
  Derivation (⟨l, A⟩ :: Γ') C → Derivation Γ C
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : List (MFormula M)} :
  (side : Γ ≥ₘ l) → Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Down h A⟩
| Up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, Up h A⟩ :: Γ') Γ] :
  (side : l ≥ C.1) → Derivation (⟨l, A⟩ :: Γ') C → Derivation Γ C
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : List (MFormula M)} :
  Derivation Γ ⟨l, A⟩ → Derivation Γ ⟨m, Up h A⟩

infix:45 " ⇒ " => Derivation

/-- Admissibility of `Exchange` over `AutoPerm` (`~ᵖ`). -/
def Exchange [HasSigma M] [HasOperator M] {C : MFormula M}
  {Γ₁ Γ₂ : List (MFormula M)} [q : AutoPerm Γ₁ Γ₂] : (Γ₁ ⇒ C) → (Γ₂ ⇒ C)
| .Identity (perm := p) => .Identity (perm := ⟨p.perm.trans q.perm⟩)
| .Weakening (perm := p) h 𝒟 => .Weakening (perm := ⟨p.perm.trans q.perm⟩) h 𝒟
| .Contraction (perm := p) h 𝒟 => .Contraction (perm := ⟨p.perm.trans q.perm⟩) h 𝒟
| .Plus_L (plus := allow) (perm := p) 𝒟₁ 𝒟₂ =>
  .Plus_L (plus := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟₁ 𝒟₂
| .Plus_R_1 (plus := allow) 𝒟 => .Plus_R_1 (plus := allow) (Exchange 𝒟)
| .Plus_R_2 (plus := allow) 𝒟 => .Plus_R_2 (plus := allow) (Exchange 𝒟)
| .Zero_L (zero := allow) (perm := p) => .Zero_L (zero := allow) (perm := ⟨p.perm.trans q.perm⟩)
| .With_L_1 (with_ := allow) (perm := p) 𝒟 =>
  .With_L_1 (with_ := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .With_L_2 (with_ := allow) (perm := p) 𝒟 =>
  .With_L_2 (with_ := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .With_R (with_ := allow) 𝒟₁ 𝒟₂ => .With_R (with_ := allow) (Exchange 𝒟₁) (Exchange 𝒟₂)
| .Top_R (top := allow) => .Top_R (top := allow)
| .Tensor_L (tensor := allow) (perm := p) 𝒟 =>
  .Tensor_L (tensor := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .Tensor_R (tensor := allow) (perm := p) 𝒟₁ 𝒟₂ =>
  .Tensor_R (tensor := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟₁ 𝒟₂
| .One_L (one := allow) (perm := p) 𝒟 => .One_L (one := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .One_R (one := allow) (perm := p) => .One_R (one := allow) (perm := ⟨p.perm.trans q.perm⟩)
| .Imp_L (imp := allow) (perm := p) side 𝒟₁ 𝒟₂ =>
  .Imp_L (imp := allow) (perm := ⟨p.perm.trans q.perm⟩) side 𝒟₁ 𝒟₂
| .Imp_R (imp := allow) 𝒟 => .Imp_R (imp := allow) (Exchange (q := ⟨PermList.cons _ q.perm⟩) 𝒟)
| .Down_L (down := allow) (perm := p) 𝒟 =>
  .Down_L (down := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .Down_R (down := allow) side 𝒟 =>
  .Down_R (down := allow) (fun x hx => side x ((PermList.mem_iff q.perm).mpr hx)) (Exchange 𝒟)
| .Up_L (up := allow) (perm := p) side 𝒟 =>
  .Up_L (up := allow) (perm := ⟨p.perm.trans q.perm⟩) side 𝒟
| .Up_R (up := allow) 𝒟 => .Up_R (up := allow) (Exchange 𝒟)

/-- Which kind of rule concludes a derivation. -/
inductive RuleKind where
| id
| struct
| left
| right
deriving DecidableEq

/-- Kind of the last rule of a derivation. -/
@[simp]
def Derivation.ruleKind [HasSigma M] [HasOperator M]
  {Γ : List (MFormula M)} {C : MFormula M} : Derivation Γ C → RuleKind
| .Identity (perm := _) => .id
| .Weakening (perm := _) _ _ | .Contraction (perm := _) _ _ => .struct
| .Plus_L (plus := _) (perm := _) _ _ | .Zero_L (zero := _) (perm := _)
| .With_L_1 (with_ := _) (perm := _) _ | .With_L_2 (with_ := _) (perm := _) _
| .Tensor_L (tensor := _) (perm := _) _ | .One_L (one := _) (perm := _) _
| .Imp_L (imp := _) (perm := _) _ _ _
| .Down_L (down := _) (perm := _) _ | .Up_L (up := _) (perm := _) _ _ => .left
| .Plus_R_1 (plus := _) _ | .Plus_R_2 (plus := _) _
| .With_R (with_ := _) _ _ | .Top_R (top := _)
| .Tensor_R (tensor := _) (perm := _) _ _ | .One_R (one := _) (perm := _)
| .Imp_R (imp := _) _ | .Down_R (down := _) _ _ | .Up_R (up := _) _ => .right

/-- True iff the active formula of a left/structural rule lands within the first `k` positions of `Γ₀` via `q : Γ ~ᵖ Γ₀`. -/
@[simp]
def Derivation.actsOnCut [HasSigma M] [HasOperator M]
  {Γ Γ₀ : List (MFormula M)} {C : MFormula M} :
  (Γ ⇒ C) → (Γ ~ᵖ Γ₀) → Nat → Bool
| .Weakening (perm := p) _ _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Contraction (perm := p) _ _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Plus_L (plus := _) (perm := p) _ _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Zero_L (zero := _) (perm := p), q, k => decide ((p.perm.trans q).track 0 < k)
| .With_L_1 (with_ := _) (perm := p) _, q, k => decide ((p.perm.trans q).track 0 < k)
| .With_L_2 (with_ := _) (perm := p) _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Tensor_L (tensor := _) (perm := p) _, q, k => decide ((p.perm.trans q).track 0 < k)
| .One_L (one := _) (perm := p) _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Imp_L (imp := _) (perm := p) _ _ _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Down_L (down := _) (perm := p) _, q, k => decide ((p.perm.trans q).track 0 < k)
| .Up_L (up := _) (perm := p) _ _, q, k => decide ((p.perm.trans q).track 0 < k)
| _, _, _ => false

/-- Bundled derivation with its context and conclusion (mirrors `MFormula`). -/
abbrev MDerivation (M : Type) [Preorder M] [HasSigma M] [HasOperator M] :=
  Σ (Γ : List (MFormula M)) (C : MFormula M), Derivation Γ C

/-- Immediate subderivation relation on `MDerivation M` (mirrors `SubFormula`). -/
inductive SubDerivation {M : Type} [Preorder M] [HasSigma M] [HasOperator M] :
  MDerivation M → MDerivation M → Prop where
| weakening {A C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (A :: Γ') Γ] (h : 𝒲 ∈ σ A.1) (D : Γ' ⇒ C) :
  SubDerivation ⟨Γ', C, D⟩ ⟨Γ, C, .Weakening (perm := perm) h D⟩
| contraction {A C : MFormula M} {Γ Γ' : List (MFormula M)}
  [perm : AutoPerm (A :: Γ') Γ] (h : 𝒞 ∈ σ A.1) (D : (A :: A :: Γ') ⇒ C) :
  SubDerivation ⟨A :: A :: Γ', C, D⟩ ⟨Γ, C, .Contraction (perm := perm) h D⟩
| plus_L_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.Plus B⟩ :: Γ') Γ]
  (D₁ : (⟨m, A⟩ :: Γ') ⇒ C) (D₂ : (⟨m, B⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨m, A⟩ :: Γ', C, D₁⟩ ⟨Γ, C, .Plus_L (plus := plus) (perm := perm) D₁ D₂⟩
| plus_L_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.Plus B⟩ :: Γ') Γ]
  (D₁ : (⟨m, A⟩ :: Γ') ⇒ C) (D₂ : (⟨m, B⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨m, B⟩ :: Γ', C, D₂⟩ ⟨Γ, C, .Plus_L (plus := plus) (perm := perm) D₁ D₂⟩
| plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : List (MFormula M)}
  (D : Γ ⇒ ⟨m, A⟩) :
  SubDerivation ⟨Γ, ⟨m, A⟩, D⟩ ⟨Γ, ⟨m, A.Plus B⟩, .Plus_R_1 (plus := plus) D⟩
| plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : List (MFormula M)}
  (D : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, B⟩, D⟩ ⟨Γ, ⟨m, A.Plus B⟩, .Plus_R_2 (plus := plus) D⟩
| with_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ :: Γ') Γ]
  (D : (⟨m, A⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨m, A⟩ :: Γ', C, D⟩ ⟨Γ, C, .With_L_1 (with_ := with_) (perm := perm) D⟩
| with_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ :: Γ') Γ]
  (D : (⟨m, B⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨m, B⟩ :: Γ', C, D⟩ ⟨Γ, C, .With_L_2 (with_ := with_) (perm := perm) D⟩
| with_R_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : List (MFormula M)}
  (D₁ : Γ ⇒ ⟨m, A⟩) (D₂ : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, A⟩, D₁⟩ ⟨Γ, ⟨m, A.With B⟩, .With_R (with_ := with_) D₁ D₂⟩
| with_R_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : List (MFormula M)}
  (D₁ : Γ ⇒ ⟨m, A⟩) (D₂ : Γ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Γ, ⟨m, B⟩, D₂⟩ ⟨Γ, ⟨m, A.With B⟩, .With_R (with_ := with_) D₁ D₂⟩
| tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, A.Tensor B⟩ :: Γ') Γ]
  (D : (⟨m, A⟩ :: ⟨m, B⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨m, A⟩ :: ⟨m, B⟩ :: Γ', C, D⟩ ⟨Γ, C, .Tensor_L (tensor := tensor) (perm := perm) D⟩
| tensor_R_1 {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (Φ₁ ++ Φ₂) Γ]
  (D₁ : Φ₁ ⇒ ⟨m, A⟩) (D₂ : Φ₂ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Φ₁, ⟨m, A⟩, D₁⟩ ⟨Γ, ⟨m, A.Tensor B⟩, .Tensor_R (tensor := tensor) (perm := perm) D₁ D₂⟩
| tensor_R_2 {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (Φ₁ ++ Φ₂) Γ]
  (D₁ : Φ₁ ⇒ ⟨m, A⟩) (D₂ : Φ₂ ⇒ ⟨m, B⟩) :
  SubDerivation ⟨Φ₂, ⟨m, B⟩, D₂⟩ ⟨Γ, ⟨m, A.Tensor B⟩, .Tensor_R (tensor := tensor) (perm := perm) D₁ D₂⟩
| one_L {m : M} [one : Allow (𝒪 m).one] {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, One⟩ :: Γ') Γ]
  (D : Γ' ⇒ C) :
  SubDerivation ⟨Γ', C, D⟩ ⟨Γ, C, .One_L (one := one) (perm := perm) D⟩
| imp_L_1 {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {C : MFormula M}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (⟨m, A.Imp B⟩ :: (Φ₁ ++ Φ₂)) Γ]
  (side : Φ₁ ≥ₘ m) (D₁ : Φ₁ ⇒ ⟨m, A⟩) (D₂ : (⟨m, B⟩ :: Φ₂) ⇒ C) :
  SubDerivation ⟨Φ₁, ⟨m, A⟩, D₁⟩ ⟨Γ, C, .Imp_L (imp := imp) (perm := perm) side D₁ D₂⟩
| imp_L_2 {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {C : MFormula M}
  {Φ₁ Φ₂ Γ : List (MFormula M)} [perm : AutoPerm (⟨m, A.Imp B⟩ :: (Φ₁ ++ Φ₂)) Γ]
  (side : Φ₁ ≥ₘ m) (D₁ : Φ₁ ⇒ ⟨m, A⟩) (D₂ : (⟨m, B⟩ :: Φ₂) ⇒ C) :
  SubDerivation ⟨⟨m, B⟩ :: Φ₂, C, D₂⟩ ⟨Γ, C, .Imp_L (imp := imp) (perm := perm) side D₁ D₂⟩
| imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : List (MFormula M)}
  (D : (⟨m, A⟩ :: Γ) ⇒ ⟨m, B⟩) :
  SubDerivation ⟨⟨m, A⟩ :: Γ, ⟨m, B⟩, D⟩ ⟨Γ, ⟨m, A.Imp B⟩, .Imp_R (imp := imp) D⟩
| down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, Down h A⟩ :: Γ') Γ]
  (D : (⟨l, A⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨l, A⟩ :: Γ', C, D⟩ ⟨Γ, C, .Down_L (down := down) (perm := perm) D⟩
| down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {Γ : List (MFormula M)}
  (side : Γ ≥ₘ l) (D : Γ ⇒ ⟨l, A⟩) :
  SubDerivation ⟨Γ, ⟨l, A⟩, D⟩ ⟨Γ, ⟨m, Down h A⟩, .Down_R (down := down) side D⟩
| up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {C : MFormula M}
  {Γ Γ' : List (MFormula M)} [perm : AutoPerm (⟨m, Up h A⟩ :: Γ') Γ]
  (side : l ≥ C.1) (D : (⟨l, A⟩ :: Γ') ⇒ C) :
  SubDerivation ⟨⟨l, A⟩ :: Γ', C, D⟩ ⟨Γ, C, .Up_L (up := up) (perm := perm) side D⟩
| up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {Γ : List (MFormula M)}
  (D : Γ ⇒ ⟨l, A⟩) :
  SubDerivation ⟨Γ, ⟨l, A⟩, D⟩ ⟨Γ, ⟨m, Up h A⟩, .Up_R (up := up) D⟩

infix:50 " ≺ᵈ " => SubDerivation

/-- Every derivation is accessible under `SubDerivation`. -/
theorem acc_subDerivation [HasSigma M] [HasOperator M]
  {Γ : List (MFormula M)} {C : MFormula M} (𝒟 : Γ ⇒ C) :
  Acc (SubDerivation (M := M)) ⟨Γ, C, 𝒟⟩ := by
  sorry

/-- `SubDerivation` is well-founded on `MDerivation M`. -/
theorem wf_subDerivation [HasSigma M] [HasOperator M] :
  WellFounded (SubDerivation (M := M)) := by
  sorry

/-- Register `SubDerivation` as the `WellFoundedRelation` for `MDerivation M`. -/
instance instWFSubDerivation [HasSigma M] [HasOperator M] :
  WellFoundedRelation (MDerivation M) where
  rel := SubDerivation
  wf := wf_subDerivation

-- =============================================================================
-- Concrete Examples
-- =============================================================================

section Test

open Formula LNLMode Derivation

/-- `A ⊕ B ⊢ A ⊕ B` -/
example (A B : Formula L) : [⟨L, A.Plus B⟩] ⇒ ⟨L, A.Plus B⟩ := by
  apply Identity

/-- `A ⊕ B ⊢ B ⊕ A` -/
example (A B : Formula L) : [⟨L, A.Plus B⟩] ⇒ ⟨L, B.Plus A⟩ := by
  apply Plus_L (A := A) (B := B) (Γ' := [])
  · apply Plus_R_2; apply Identity
  · apply Plus_R_1; apply Identity

/-- `A ⊗ B ⊢ B ⊗ A` -/
example (A B : Formula L) : [⟨L, A.Tensor B⟩] ⇒ ⟨L, B.Tensor A⟩ := by
  apply Tensor_L (A := A) (B := B) (Γ' := [])
  refine Tensor_R (Φ₁ := [⟨L, B⟩]) (Φ₂ := [⟨L, A⟩]) ?_ ?_
  · apply Identity
  · apply Identity

/-- `A, A ⊸ B ⊢ B` -/
example (A B : Formula L) : [⟨L, A⟩, ⟨L, A.Imp B⟩] ⇒ ⟨L, B⟩ := by
  refine Imp_L (A := A) (B := B) (Φ₁ := [⟨L, A⟩]) (Φ₂ := []) ?_ ?_ ?_
  · intro x hx; rw [List.mem_singleton] at hx; rw [hx]
  · apply Identity
  · apply Identity

/-- `⊢ A ⊸ B ⊸ (A ⊗ B)` -/
example (A B : Formula L) : [] ⇒ ⟨L, A.Imp (B.Imp (A.Tensor B))⟩ := by
  apply Imp_R; apply Imp_R
  refine Tensor_R (Φ₁ := [⟨L, A⟩]) (Φ₂ := [⟨L, B⟩]) ?_ ?_
  · apply Identity
  · apply Identity

/-- `A : U ⊢ A ⊗ A` -/
example (A : Formula U) [Allow (𝒪 U).tensor] : [⟨U, A⟩] ⇒ ⟨U, A.Tensor A⟩ := by
  refine Contraction (A := ⟨U, A⟩) (Γ' := []) ?_ ?_
  · dsimp; decide
  · refine Tensor_R (Φ₁ := [⟨U, A⟩]) (Φ₂ := [⟨U, A⟩]) ?_ ?_
    · apply Identity
    · apply Identity

/-- `A : U, B : L ⊢ B` -/
example (A : Formula U) (B : Formula L) : [⟨U, A⟩, ⟨L, B⟩] ⇒ ⟨L, B⟩ := by
  refine Weakening (A := ⟨U, A⟩) (Γ' := [⟨L, B⟩]) ?_ ?_
  · dsimp; decide
  · apply Identity

/-- `↓A ⊢ ↓A` -/
example (A : Formula U) [Allow (𝒪 L).down] : [⟨L, Down L_le_U A⟩] ⇒ ⟨L, Down L_le_U A⟩ := by
  refine Down_L (h := L_le_U) (A := A) (Γ' := []) ?_
  apply Down_R
  · intro x hx; rw [List.mem_singleton] at hx; rw [hx]
  · apply Identity

/-- External `Exchange` turns `[B, A] ⇒ B ⊗ A` into `[A, B] ⇒ B ⊗ A`. -/
example (A B : Formula L) : [⟨L, A⟩, ⟨L, B⟩] ⇒ ⟨L, B.Tensor A⟩ :=
  Exchange (Γ₁ := [⟨L, B⟩, ⟨L, A⟩])
    (Tensor_R (Φ₁ := [⟨L, B⟩]) (Φ₂ := [⟨L, A⟩]) Identity Identity)

end Test
