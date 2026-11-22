import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula
import MathProject.ProofTheory.Adjoint.Context

/-!
# Context-based ADJE Derivation (`Derivation`)

ADJE sequent calculus (all 21 rules, following `wipe/ADJE.lean`) formulated over
`Context` (`empty | cons | join`) instead of `List`.
-/

open Formula Context

variable {M : Type} [Preorder M]

/-- Sequent derivation for ADJE over `Context`. -/
inductive Derivation [HasSigma M] : Context (MFormula M) → {m : M} → Formula m → Type where
| Identity {m : M} {A : Formula m} {Γ : Context (MFormula M)}
    [h : IsOne ⟨m, A⟩ Γ] :
    Derivation Γ A
/- Structural -/
| Weakening {m k : M} {A : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A⟩ Γ Γ'] :
    (h : 𝒲 ∈ σ m) → Derivation Γ' C → Derivation Γ C
| Contraction {m k : M} {A : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A⟩ Γ Γ'] :
    (h : 𝒞 ∈ σ m) → Derivation (⟨m, A⟩ ::ᶜ Γ) C → Derivation Γ C
/- Plus and Zero -/
| Plus_L {m k : M} {A B : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A.Plus B⟩ Γ Γ'] :
    Derivation (⟨m, A⟩ ::ᶜ Γ') C →
    Derivation (⟨m, B⟩ ::ᶜ Γ') C →
    Derivation Γ C
| Plus_R_1 {m : M} {A B : Formula m} {Γ : Context (MFormula M)} :
    Derivation Γ A → Derivation Γ (A.Plus B)
| Plus_R_2 {m : M} {A B : Formula m} {Γ : Context (MFormula M)} :
    Derivation Γ B → Derivation Γ (A.Plus B)
| Zero_L {m k : M} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, Zero⟩ Γ Γ'] :
    Derivation Γ C
-- no Zero_R
/- With and Top -/
| With_L_1 {m k : M} {A B : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A.With B⟩ Γ Γ'] :
    Derivation (⟨m, A⟩ ::ᶜ Γ') C → Derivation Γ C
| With_L_2 {m k : M} {A B : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A.With B⟩ Γ Γ'] :
    Derivation (⟨m, B⟩ ::ᶜ Γ') C → Derivation Γ C
| With_R {m : M} {A B : Formula m} {Γ : Context (MFormula M)} :
    Derivation Γ A → Derivation Γ B → Derivation Γ (A.With B)
-- no Top_L
| Top_R {m : M} {Γ : Context (MFormula M)} :
    Derivation Γ (Top : Formula m)
/- Tensor and One -/
| Tensor_L {m k : M} {A B : Formula m} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, A.Tensor B⟩ Γ Γ'] :
    Derivation (⟨m, A⟩ ::ᶜ ⟨m, B⟩ ::ᶜ Γ') C → Derivation Γ C
| Tensor_R {m : M} {A B : Formula m} {Φ₁ Φ₂ Γ : Context (MFormula M)}
    {sp : Split Φ₁ Φ₂ Γ} :
    Derivation Φ₁ A → Derivation Φ₂ B → Derivation Γ (A.Tensor B)
| One_L {m k : M} {C : Formula k} {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, One⟩ Γ Γ'] :
    Derivation Γ' C → Derivation Γ C
| One_R {m : M} {Γ : Context (MFormula M)}
    [h : IsEmpty Γ] :
    Derivation Γ (One : Formula m)
/- Imp -/
| Imp_L {m k : M} {A B : Formula m} {C : Formula k}
    {Γ Γ' Φ₁ Φ₂ : Context (MFormula M)}
    [ext : Extract ⟨m, A.Imp B⟩ Γ Γ']
    {sp : Split Φ₁ Φ₂ Γ'} :
    (side : Φ₁ ≥ᶜ m) →
    Derivation Φ₁ A →
    Derivation (⟨m, B⟩ ::ᶜ Φ₂) C →
    Derivation Γ C
| Imp_R {m : M} {A B : Formula m} {Γ : Context (MFormula M)} :
    Derivation (⟨m, A⟩ ::ᶜ Γ) B → Derivation Γ (A.Imp B)
/- Shift -/
| Down_L {m l k : M} {h : m ≤ l} {A : Formula l} {C : Formula k}
    {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, Down h A⟩ Γ Γ'] :
    Derivation (⟨l, A⟩ ::ᶜ Γ') C → Derivation Γ C
| Down_R {m l : M} {h : m ≤ l} {A : Formula l} {Γ : Context (MFormula M)} :
    (side : Γ ≥ᶜ l) → Derivation Γ A → Derivation Γ (Down h A)
| Up_L {l m k : M} {h : l ≤ m} {A : Formula l} {C : Formula k}
    {Γ Γ' : Context (MFormula M)}
    [ext : Extract ⟨m, Up h A⟩ Γ Γ'] :
    (side : l ≥ k) → Derivation (⟨l, A⟩ ::ᶜ Γ') C → Derivation Γ C
| Up_R {l m : M} {h : l ≤ m} {A : Formula l} {Γ : Context (MFormula M)} :
    Derivation Γ A → Derivation Γ (Up h A)

infix:45 " ⇒ " => Derivation

-- =============================================================================
-- Concrete Examples (using `apply`)
-- =============================================================================

section Test

open Formula LNLMode Derivation Context

/-- `A ⊕ B ⊢ A ⊕ B` (directly by `Id`) -/
example (A B : Formula L) : ctx[⟨L, A.Plus B⟩] ⇒ A.Plus B := by
  apply Identity

/-- `A ⊕ B ⊢ B ⊕ A` (`Plus_L` + `Plus_R_1` / `Plus_R_2`) -/
example (A B : Formula L) : ctx[⟨L, A.Plus B⟩] ⇒ B.Plus A := by
  apply Plus_L (A := A) (B := B)
  · apply Plus_R_2
    apply Identity
  · apply Plus_R_1
    apply Identity

/-- `A ⊗ B ⊢ B ⊗ A` (order swapped cleanly via `Split`) -/
example (A B : Formula L) : ctx[⟨L, A.Tensor B⟩] ⇒ B.Tensor A := by
  apply Tensor_L (A := A) (B := B)
  apply Tensor_R (sp := .cons_right (.cons_left .empty))
  · apply Identity
  · apply Identity

/-- `A, A ⊸ B ⊢ B` -/
example (A B : Formula L) : ctx[⟨L, A⟩, ⟨L, A.Imp B⟩] ⇒ B := by
  apply Imp_L (A := A) (B := B) (sp := .cons_left .empty)
  · exact ⟨le_rfl, trivial⟩
  · apply Identity
  · apply Identity

/-- `⊢ A ⊸ B ⊸ (A ⊗ B)` -/
example (A B : Formula L) : ctx[] ⇒ A.Imp (B.Imp (A.Tensor B)) := by
  apply Imp_R
  apply Imp_R
  apply Tensor_R (sp := .cons_right (.cons_left .empty))
  · apply Identity
  · apply Identity

/-- `A : U ⊢ A ⊗ A` (`Contraction` at unrestricted mode `U`) -/
example (A : Formula U) : ctx[⟨U, A⟩] ⇒ A.Tensor A := by
  apply Contraction (A := A)
  · decide
  · apply Tensor_R (sp := .cons_left (.cons_right .empty))
    · apply Identity
    · apply Identity

/-- `A : U, B : L ⊢ B` (`Weakening` at unrestricted mode `U`) -/
example (A : Formula U) (B : Formula L) : ctx[⟨U, A⟩, ⟨L, B⟩] ⇒ B := by
  apply Weakening (A := A)
  · decide
  · apply Identity

/-- `↓A ⊢ ↓A` (`Down_L` + `Down_R`) -/
example (A : Formula U) : ctx[⟨L, Down L_le_U A⟩] ⇒ Down L_le_U A := by
  apply Down_L (h := L_le_U) (A := A)
  apply Down_R
  · exact ⟨le_rfl, trivial⟩
  · apply Identity

-- =============================================================================
-- `cons_n` Decomposition Examples (`.left` = Principal / `.right` = Commutative)
-- =============================================================================

/-- Inspect how `Derivation (cons_n (n + 1) ⟨m, φ⟩ Γ₂) C` decomposes directly by `match`. -/
private def classifyConsN {M : Type} [Preorder M] [HasSigma M]
    {n : Nat} {m k : M} {φ : Formula m} {C : Formula k}
    {Γ₂ : Context (MFormula M)} :
    cons_n (n + 1) ⟨m, φ⟩ Γ₂ ⇒ C → String
  | .Plus_L (ext := .left ext_L) _ _ =>
    let _ := allEq_extract (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) ext_L
    "principal (left)"
  | .Plus_L (ext := .right _ext_R) _ _ =>
    "commutative (right)"
  | .Tensor_R (sp := .join sp_L _sp_R) _ _ =>
    let _ := allEq_split (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) sp_L
    "tensor_r (join split)"
  | _ => "other"

/-- Tactic-mode `example` to inspect the InfoView in each `cons_n` branch. -/
example {M : Type} [Preorder M] [HasSigma M]
    {n : Nat} {m k : M} {φ : Formula m} {C : Formula k}
    {Γ₂ : Context (MFormula M)}
    (ℰ : cons_n (n + 1) ⟨m, φ⟩ Γ₂ ⇒ C) : True := by
  match C, ℰ with
  | C, .Plus_L (m := l) (A := α) (B := β) (ext := .left (Γ₁' := Δ') prin) ℰ₁ ℰ₂ =>
    have ⟨hx, hΔ'⟩ := allEq_extract (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) prin
    injection hx with l_eq f_eq
    subst l_eq
    cases eq_of_heq f_eq
    -- Principal: `φ` が `α.Plus β` に単一化され、`Δ'` の `AllEq` も保たれる
    trivial
  | C, .Plus_L (m := l) (A := α) (B := β) (ext := .right (Γ₂' := Γ₂') comm) ℰ₁ ℰ₂ =>
    -- Commutative: `comm : Extract ⟨l, α.Plus β⟩ Γ₂ Γ₂'`
    trivial
  | _, .Tensor_R (A := α) (B := β)
    (sp := .join (L₁ := Δ₁) (R₁ := Δ₂) (L₂ := Γ₂₁) (R₂ := Γ₂₂) sp_L sp_R) ℰ₁ ℰ₂ =>
    have ⟨hΔ₁, hΔ₂⟩ := allEq_split (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) sp_L
    -- `Δ₁, Δ₂` は `AllEq ⟨m, φ⟩` を保ち、`sp_R : Split Γ₂₁ Γ₂₂ Γ₂` が得られる
    trivial
  | C, .Imp_L (m := l) (A := α) (B := β)
    (ext := .left (Γ₁' := Δ') prin)
    (sp := .join (L₁ := Δ₁) (R₁ := Δ₂) (L₂ := Γ₂₁) (R₂ := Γ₂₂) sp_L sp_R)
    side ℰ₁ ℰ₂ =>
    have ⟨hx, hΔ'⟩ := allEq_extract (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) prin
    injection hx with l_eq f_eq
    subst l_eq
    cases eq_of_heq f_eq
    have ⟨hΔ₁, hΔ₂⟩ := allEq_split hΔ' sp_L
    -- Principal (`Imp_L`): `φ = α.Imp β`、前提 `ℰ₁, ℰ₂` も `(Δ₁ ++ᶜ Γ₂₁)` / `(Δ₂ ++ᶜ Γ₂₂)` に綺麗に割れる
    trivial
  | C, .Imp_L (m := l) (A := α) (B := β)
    (ext := .right (Γ₂' := Γ₂') comm)
    (sp := .join (L₁ := Δ₁) (R₁ := Δ₂) (L₂ := Γ₂₁) (R₂ := Γ₂₂) sp_L sp_R)
    side ℰ₁ ℰ₂ =>
    have ⟨hΔ₁, hΔ₂⟩ := allEq_split (allEq_rep (α := MFormula M) (n + 1) ⟨m, φ⟩) sp_L
    /-
        Commutative (`Imp_L`):
        `comm : Extract ⟨l, α.Imp β⟩ Γ₂ Γ₂'` と `sp_R : Split Γ₂₁ Γ₂₂ Γ₂'` がそのまま手に入る
    -/
    trivial
  | _, _ => trivial

private abbrev atomP : Formula U := .Atom "p"
private abbrev atomQ : Formula U := .Atom "q"
private abbrev atomD : Formula U := .Atom "d"
private abbrev pPlusQ : Formula U := atomP.Plus atomQ

/-- Case A (`n = 1`, `Γ₂ = ctx[pPlusQ, atomD]`):
    `Plus_L` extracts from `Γ₂` (`.right`) -> Commutative. -/
private def derivA : cons_n 1 ⟨U, pPlusQ⟩ ctx[⟨U, pPlusQ⟩, ⟨U, atomD⟩] ⇒ pPlusQ := by
  apply Plus_L (A := atomP) (B := atomQ) (ext := .right .head)
  · apply Weakening (A := pPlusQ); · decide
    apply Weakening (A := atomD); · decide
    apply Plus_R_1; apply Identity
  · apply Weakening (A := pPlusQ); · decide
    apply Weakening (A := atomD); · decide
    apply Plus_R_2; apply Identity

/-- Case B (`n = 2`, `Γ₂ = ctx[atomD]`):
    `Plus_L` extracts the 2nd copy from `rep 2` (`.left`) -> Principal. -/
private def derivB : cons_n 2 ⟨U, pPlusQ⟩ ctx[⟨U, atomD⟩] ⇒ pPlusQ := by
  apply Plus_L (A := atomP) (B := atomQ) (ext := .left (.tail .head))
  · apply Weakening (A := pPlusQ); · decide
    apply Weakening (A := atomD); · decide
    apply Plus_R_1; apply Identity
  · apply Weakening (A := pPlusQ); · decide
    apply Weakening (A := atomD); · decide
    apply Plus_R_2; apply Identity

/-- `Tensor_R` over `cons_n 1 ⟨U, atomP⟩ ctx[⟨U, atomQ⟩]`: `Split` splits cleanly at `.join`. -/
private def derivTensor :
    cons_n 1 ⟨U, atomP⟩ ctx[⟨U, atomQ⟩] ⇒ atomP.Tensor atomQ := by
  apply Tensor_R (sp := .join (.cons_left .empty) (.cons_right .empty))
  · apply Identity
  · apply Identity

#eval classifyConsN derivA
-- "commutative (right)"
#eval classifyConsN derivB
-- "principal (left)"
#eval classifyConsN derivTensor
-- "tensor_r (join split)"

end Test
