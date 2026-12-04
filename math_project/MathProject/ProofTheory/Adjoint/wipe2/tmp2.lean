import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.Context
import MathProject.ProofTheory.Adjoint.Perm
import MathProject.ProofTheory.Adjoint.ConsN

/-!
# Context-based ADJE Derivation with Unified `AutoPerm` (`tmp2.lean`)

ADJE sequent calculus (all 21 rules) over `Context` using `[perm : AutoPerm ... Γ]`
uniformly before `:`, with `Exchange` proved externally (`def Exchange`).
-/

open Formula Context

namespace Context.Perm

/-- `Perm` (`~ᶜ`) preserves `DoI` (`≥ᶜ`). -/
theorem doI_iff {M : Type} [Preorder M] [HasOperator M] {k : M} :
  {Γ₁ Γ₂ : Context (MFormula M)} → (Γ₁ ~ᶜ Γ₂) → (Γ₁ ≥ᶜ k ↔ Γ₂ ≥ᶜ k)
| _, _, .refl _ => Iff.rfl
| _, _, .symm p => (doI_iff p).symm
| _, _, .trans p₁ p₂ => (doI_iff p₁).trans (doI_iff p₂)
| _, _, .empty_join => by simp
| _, _, .join_empty => by simp
| _, _, .join_comm => by simp [and_comm]
| _, _, .join_assoc => by simp [and_assoc]
| _, _, .cons_join => by simp
| _, _, .cons_cong p => by simp [doI_iff p]
| _, _, .join_cong pL pR => by simp [doI_iff pL, doI_iff pR]

theorem doI {M : Type} [Preorder M] [HasOperator M] {k : M}
  {Γ₁ Γ₂ : Context (MFormula M)} (p : Γ₁ ~ᶜ Γ₂) (h : Γ₁ ≥ᶜ k) : Γ₂ ≥ᶜ k :=
  (doI_iff p).mp h

end Context.Perm

variable {M : Type} [Preorder M]

/-- Sequent derivation for ADJE over `Context` using `[perm : AutoPerm ... Γ]` uniformly. -/
inductive Derivation [HasSigma M] [HasOperator M] :
Context (MFormula M) → {m : M} → Formula m → Type where
/- Identity -/
| Identity {m : M} {A : Formula m} {Γ : Context (MFormula M)} [perm : AutoPerm ctx[⟨m, A⟩] Γ] :
  Derivation Γ A
/- Structural -/
| Weakening {m k : M} {A : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
  [perm : AutoPerm (⟨m, A⟩ ::ᶜ Γ') Γ] :
  (h : 𝒲 ∈ σ m) → Derivation Γ' C → Derivation Γ C
| Contraction {m k : M} {A : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
  [perm : AutoPerm (⟨m, A⟩ ::ᶜ Γ') Γ] :
  (h : 𝒞 ∈ σ m) → Derivation (⟨m, A⟩ ::ᶜ ⟨m, A⟩ ::ᶜ Γ') C → Derivation Γ C
/- Plus and Zero -/
| Plus_L {m k : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, A.Plus B⟩ ::ᶜ Γ') Γ] :
  Derivation (⟨m, A⟩ ::ᶜ Γ') C → Derivation (⟨m, B⟩ ::ᶜ Γ') C → Derivation Γ C
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Context (MFormula M)} :
  Derivation Γ A → Derivation Γ (A.Plus B)
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Context (MFormula M)} :
  Derivation Γ B → Derivation Γ (A.Plus B)
| Zero_L {m k : M} [zero : Allow (𝒪 m).zero] {C : Formula k} {Γ Γ' : Context (MFormula M)}
  [perm : AutoPerm (⟨m, Zero⟩ ::ᶜ Γ') Γ] :
  Derivation Γ C
-- no Zero_R
/- With and Top -/
| With_L_1 {m k : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ ::ᶜ Γ') Γ] :
  Derivation (⟨m, A⟩ ::ᶜ Γ') C → Derivation Γ C
| With_L_2 {m k : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, A.With B⟩ ::ᶜ Γ') Γ] :
  Derivation (⟨m, B⟩ ::ᶜ Γ') C → Derivation Γ C
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Context (MFormula M)} :
  Derivation Γ A → Derivation Γ B → Derivation Γ (A.With B)
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] {Γ : Context (MFormula M)} :
  Derivation Γ (Top : Formula m)
/- Tensor and One -/
| Tensor_L {m k : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, A.Tensor B⟩ ::ᶜ Γ') Γ] :
  Derivation (⟨m, A⟩ ::ᶜ ⟨m, B⟩ ::ᶜ Γ') C → Derivation Γ C
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Φ₁ Φ₂ Γ : Context (MFormula M)} [perm : AutoPerm (Φ₁ ++ᶜ Φ₂) Γ] :
  Derivation Φ₁ A → Derivation Φ₂ B → Derivation Γ (A.Tensor B)
| One_L {m k : M} [one : Allow (𝒪 m).one] {C : Formula k} {Γ Γ' : Context (MFormula M)}
  [perm : AutoPerm (⟨m, One⟩ ::ᶜ Γ') Γ] :
  Derivation Γ' C → Derivation Γ C
| One_R {m : M} [one : Allow (𝒪 m).one] {Γ : Context (MFormula M)} [perm : AutoPerm ctx[] Γ] :
  Derivation Γ (One : Formula m)
/- Imp -/
| Imp_L {m k : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {C : Formula k}
  {Φ₁ Φ₂ Γ : Context (MFormula M)} [perm : AutoPerm (⟨m, A.Imp B⟩ ::ᶜ (Φ₁ ++ᶜ Φ₂)) Γ] :
  (side : Φ₁ ≥ᶜ m) → Derivation Φ₁ A → Derivation (⟨m, B⟩ ::ᶜ Φ₂) C → Derivation Γ C
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Context (MFormula M)} :
  Derivation (⟨m, A⟩ ::ᶜ Γ) B → Derivation Γ (A.Imp B)
/- Shift -/
| Down_L {m l k : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, Down h A⟩ ::ᶜ Γ') Γ] :
  Derivation (⟨l, A⟩ ::ᶜ Γ') C → Derivation Γ C
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Context (MFormula M)} :
  (side : Γ ≥ᶜ l) → Derivation Γ A → Derivation Γ (Down h A)
| Up_L {l m k : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {C : Formula k}
  {Γ Γ' : Context (MFormula M)} [perm : AutoPerm (⟨m, Up h A⟩ ::ᶜ Γ') Γ] :
  (side : l ≥ k) → Derivation (⟨l, A⟩ ::ᶜ Γ') C → Derivation Γ C
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : Context (MFormula M)} :
  Derivation Γ A → Derivation Γ (Up h A)

infix:45 " ⇒ " => Derivation

/-- Admissibility of `Exchange` over `AutoPerm` (`~ᶜ`). -/
def Exchange [HasSigma M] [HasOperator M] {k : M} {C : Formula k}
  {Γ₁ Γ₂ : Context (MFormula M)} [q : AutoPerm Γ₁ Γ₂] : (Γ₁ ⇒ C) → (Γ₂ ⇒ C)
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
| .Imp_R (imp := allow) 𝒟 => .Imp_R (imp := allow) (Exchange (q := ⟨Perm.cons_cong q.perm⟩) 𝒟)
| .Down_L (down := allow) (perm := p) 𝒟 =>
  .Down_L (down := allow) (perm := ⟨p.perm.trans q.perm⟩) 𝒟
| .Down_R (down := allow) side 𝒟 =>
  .Down_R (down := allow) (Perm.doI q.perm side) (Exchange 𝒟)
| .Up_L (up := allow) (perm := p) side 𝒟 =>
  .Up_L (up := allow) (perm := ⟨p.perm.trans q.perm⟩) side 𝒟
| .Up_R (up := allow) 𝒟 => .Up_R (up := allow) (Exchange 𝒟)

section Test

open Formula LNLMode Derivation Context

-- =============================================================================
-- Concrete Examples
-- =============================================================================

/-- `A ⊕ B ⊢ A ⊕ B` -/
example (A B : Formula L) : ctx[⟨L, A.Plus B⟩] ⇒ A.Plus B := by
  apply Identity

/-- `A ⊕ B ⊢ B ⊕ A` -/
example (A B : Formula L) : ctx[⟨L, A.Plus B⟩] ⇒ B.Plus A := by
  apply Plus_L (A := A) (B := B) (Γ' := ctx[])
  · apply Plus_R_2; apply Identity
  · apply Plus_R_1; apply Identity

/-- `A ⊗ B ⊢ B ⊗ A` -/
example (A B : Formula L) : ctx[⟨L, A.Tensor B⟩] ⇒ B.Tensor A := by
  apply Tensor_L (A := A) (B := B) (Γ' := ctx[])
  · refine Tensor_R (Φ₁ := ctx[⟨L, B⟩]) (Φ₂ := ctx[⟨L, A⟩]) ?_ ?_
    · apply Identity
    · apply Identity

/-- `A, A ⊸ B ⊢ B` -/
example (A B : Formula L) : ctx[⟨L, A⟩, ⟨L, A.Imp B⟩] ⇒ B := by
  refine Imp_L (A := A) (B := B) (Φ₁ := ctx[⟨L, A⟩]) (Φ₂ := ctx[]) ?_ ?_ ?_
  · exact ⟨le_rfl, trivial⟩
  · apply Identity
  · apply Identity

/-- `⊢ A ⊸ B ⊸ (A ⊗ B)` -/
example (A B : Formula L) : ctx[] ⇒ A.Imp (B.Imp (A.Tensor B)) := by
  apply Imp_R; apply Imp_R
  refine Tensor_R (Φ₁ := ctx[⟨L, A⟩]) (Φ₂ := ctx[⟨L, B⟩]) ?_ ?_
  · apply Identity
  · apply Identity

/-- `A : U ⊢ A ⊗ A` -/
example (A : Formula U) [Allow (𝒪 U).tensor] : ctx[⟨U, A⟩] ⇒ A.Tensor A := by
  refine Contraction (A := A) (Γ' := ctx[]) ?_ ?_
  · decide
  · refine Tensor_R (Φ₁ := ctx[⟨U, A⟩]) (Φ₂ := ctx[⟨U, A⟩]) ?_ ?_
    · apply Identity
    · apply Identity

/-- `A : U, B : L ⊢ B` -/
example (A : Formula U) (B : Formula L) : ctx[⟨U, A⟩, ⟨L, B⟩] ⇒ B := by
  refine Weakening (A := A) (Γ' := ctx[⟨L, B⟩]) ?_ ?_
  · decide
  · apply Identity

/-- `↓A ⊢ ↓A` -/
example (A : Formula U) [Allow (𝒪 L).down] : ctx[⟨L, Down L_le_U A⟩] ⇒ Down L_le_U A := by
  refine Down_L (h := L_le_U) (A := A) (Γ' := ctx[]) ?_
  apply Down_R
  · exact ⟨le_rfl, trivial⟩
  · apply Identity

/-- External `Exchange` turns `ctx[A] ++ᶜ ctx[B] ⇒ A ⊗ B` into `ctx[A, B] ⇒ A ⊗ B`. -/
example (A B : Formula L) : ctx[⟨L, A⟩, ⟨L, B⟩] ⇒ A.Tensor B :=
  Exchange (Γ₁ := ctx[⟨L, A⟩] ++ᶜ ctx[⟨L, B⟩])
    (Tensor_R (Φ₁ := ctx[⟨L, A⟩]) (Φ₂ := ctx[⟨L, B⟩]) Identity Identity)

-- /-- Tactic-mode `match` outline for `Tensor_R` and `Imp_L` on `cons_n (n + 1) ⟨m, φ⟩ Γ₂ ⇒ C`. -/
-- example {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
--   {n : Nat} {m k : M} {φ : Formula m} {C : Formula k}
--   {Γ₂ : Context (MFormula M)}
--   (ℰ : cons_n (n + 1) ⟨m, φ⟩ Γ₂ ⇒ C) : True := by
--   match C, ℰ with
--   | _, .Tensor_R (tensor := _) (A := α) (B := β) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (perm := p) ℰ₁ ℰ₂ =>
--     -- ここで `p.perm : (Φ₁ ++ᶜ Φ₂) ~ᶜ cons_n (n + 1) ⟨m, φ⟩ Γ₂` が得られる
--     -- → `Perm` の 2 分割補題で `n₁ + n₂ = n + 1`, `Γ₂ ~ᶜ Γ₂₁ ++ᶜ Γ₂₂`,
--     --    `Φ₁ ~ᶜ cons_n n₁ ⟨m, φ⟩ Γ₂₁`, `Φ₂ ~ᶜ cons_n n₂ ⟨m, φ⟩ Γ₂₂` に分離する
--     have _ : (Φ₁ ++ᶜ Φ₂) ~ᶜ cons_n (n + 1) ⟨m, φ⟩ Γ₂ := p.perm
--     sorry
--   | C, .Imp_L (m := l) (imp := _) (A := α) (B := β) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (perm := p) side ℰ₁ ℰ₂ =>
--     -- ここで `p.perm : (⟨l, α.Imp β⟩ ::ᶜ (Φ₁ ++ᶜ Φ₂)) ~ᶜ cons_n (n + 1) ⟨m, φ⟩ Γ₂` が得られる
--     -- 1) `Perm` の単一要素分離補題で Principal (`⟨l, α.Imp β⟩ = ⟨m, φ⟩`) / Commutative (`Γ₂` 側) に分離
--     -- 2) さらに 2 分割補題で `Φ₁ ++ᶜ Φ₂` を `rep ...` 側と `Γ₂` 側に分離する
--     have _ : (⟨l, α.Imp β⟩ ::ᶜ (Φ₁ ++ᶜ Φ₂)) ~ᶜ cons_n (n + 1) ⟨m, φ⟩ Γ₂ := p.perm
--     sorry
--   | _, _ => sorry

example {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
  {n : Nat} {m k : M} {φ : Formula m} {C : Formula k}
  {Δ Γ : Context (MFormula M)}
  (c : ConsN n ⟨m, φ⟩ Δ Γ) (ℰ : Γ ⇒ C) : True := by
  match c, C, ℰ with
  | .weakening, _, ℰ =>
    sorry
  | .principal c', C, .Plus_L (plus := _) (perm := perm) ℰ₁ ℰ₂ =>
    sorry
  | .principal c', C, .Imp_L (imp := _) (perm := perm) side ℰ₁ ℰ₂ =>
    sorry
  | .principal c', _, .Tensor_R (tensor := _) (perm := perm) ℰ₁ ℰ₂ =>
    sorry
  | .commutative c', C, .Plus_L (plus := _) (perm := perm) ℰ₁ ℰ₂ =>
    sorry
  | .commutative c', _, .Tensor_R (tensor := _) (perm := perm) ℰ₁ ℰ₂ =>
    sorry
  | .commutative c', C, .Imp_L (imp := _) (perm := perm) side ℰ₁ ℰ₂ =>
    sorry
  | _, _, _ =>
    sorry

end Test
