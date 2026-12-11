import AI_SANDBOX.AdjointLogic2.ADJE

/-!
# Examples (Section 2.1 of the thesis)

* shifts distribute over connectives,
* shifts within a single mode are no-ops: `↓ᵐₘ Aₘ ⊣⊢ Aₘ ⊣⊢ ↑ᵐₘ Aₘ`,
* shifts compose: `↑ˡₘ ↑ᵐₖ Aₖ ⊣⊢ ↑ˡₖ Aₖ`,
* `0` and `⊤` are the units of `⊕` and `&`,
* the instance `L ≤ U` (linear / unrestricted) where `!A := ↓ᵁₗ ↑ᵁₗ A` behaves like the
  exponential of linear logic.

All derivations below are cut-free.
-/

universe u

namespace AdjointLogic

open StructRule

section General

variable {M : Type u} [AdjointModes M]

/-- `↓ᵐₖ (Aₘ ⊸ Bₘ) ⊢ ↓ᵐₖ Aₘ ⊸ ↓ᵐₖ Bₘ` (downshift distributes over implication). -/
example {k m : M} (h : k ≤ m) (A B : Prp m) :
    ({⟨k, .down h (A ⊸ B)⟩} : Ctx M) ⊩ᴱ (.down h A ⊸ .down h B) := by
  apply Deriv.lolliR
  have d₀ : (⟨m, A ⊸ B⟩ ::ₘ ({⟨m, A⟩} + 0) : Ctx M) ⊩ᴱ B :=
    .lolliL (by simp) (.id rfl A) (.id' rfl B)
  have d₁ : (⟨m, A⟩ ::ₘ {⟨m, A ⊸ B⟩} : Ctx M) ⊩ᴱ Prp.down h B :=
    .downR (by simp) (d₀.cast (by ctx_eq))
  have d₂ : (⟨m, A ⊸ B⟩ ::ₘ {⟨k, .down h A⟩} : Ctx M) ⊩ᴱ Prp.down h B :=
    (Deriv.downL d₁).cast (by ctx_eq)
  exact (Deriv.downL d₂).cast (by ctx_eq)

/-- `↑ᵐₖ (Aₖ & Bₖ) ⊢ ↑ᵐₖ Aₖ & ↑ᵐₖ Bₖ` (upshift distributes over `&`). -/
example {k m : M} (h : k ≤ m) (A B : Prp k) :
    ({⟨m, .up h (A &ₐ B)⟩} : Ctx M) ⊩ᴱ (.up h A &ₐ .up h B) :=
  .ampR (.upR (.upL le_rfl (.ampL₁ (.id rfl A))))
    (.upR (.upL le_rfl (.ampL₂ (.id rfl B))))

/-- `↓ᵐₘ Aₘ ⊢ Aₘ` -/
example {m : M} (A : Prp m) : ({⟨m, .down le_rfl A⟩} : Ctx M) ⊩ᴱ A :=
  .downL (.id rfl A)

/-- `Aₘ ⊢ ↓ᵐₘ Aₘ` -/
example {m : M} (A : Prp m) : ({⟨m, A⟩} : Ctx M) ⊩ᴱ Prp.down (le_refl m) A :=
  .downR (by simp) (.id rfl A)

/-- `↑ᵐₘ Aₘ ⊢ Aₘ` -/
example {m : M} (A : Prp m) : ({⟨m, .up le_rfl A⟩} : Ctx M) ⊩ᴱ A :=
  .upL le_rfl (.id rfl A)

/-- `Aₘ ⊢ ↑ᵐₘ Aₘ` -/
example {m : M} (A : Prp m) : ({⟨m, A⟩} : Ctx M) ⊩ᴱ Prp.up (le_refl m) A :=
  .upR (.id rfl A)

/-- `↑ˡₘ ↑ᵐₖ Aₖ ⊢ ↑ˡₖ Aₖ` -/
example {k m l : M} (hkm : k ≤ m) (hml : m ≤ l) (A : Prp k) :
    ({⟨l, .up hml (.up hkm A)⟩} : Ctx M) ⊩ᴱ Prp.up (hkm.trans hml) A :=
  .upR (.upL hkm (.upL le_rfl (.id rfl A)))

/-- `↑ˡₖ Aₖ ⊢ ↑ˡₘ ↑ᵐₖ Aₖ` -/
example {k m l : M} (hkm : k ≤ m) (hml : m ≤ l) (A : Prp k) :
    ({⟨l, .up (hkm.trans hml) A⟩} : Ctx M) ⊩ᴱ Prp.up hml (.up hkm A) :=
  .upR (.upR (.upL le_rfl (.id rfl A)))

/-- `Aₘ ⊕ 0ₘ ⊢ Aₘ` (`0` is the unit of `⊕`). -/
example {m : M} (A : Prp m) : ({⟨m, A ⊕ₐ 𝟎⟩} : Ctx M) ⊩ᴱ A :=
  .plusL (.id rfl A) .zeroL

/-- `Aₘ ⊢ Aₘ ⊕ 0ₘ` -/
example {m : M} (A : Prp m) : ({⟨m, A⟩} : Ctx M) ⊩ᴱ (A ⊕ₐ 𝟎) :=
  .plusR₁ (.id rfl A)

/-- `Aₘ & ⊤ₘ ⊢ Aₘ` (`⊤` is the unit of `&`). -/
example {m : M} (A : Prp m) : ({⟨m, A &ₐ ⊤ₐ⟩} : Ctx M) ⊩ᴱ A :=
  .ampL₁ (.id rfl A)

/-- `Aₘ ⊢ Aₘ & ⊤ₘ` -/
example {m : M} (A : Prp m) : ({⟨m, A⟩} : Ctx M) ⊩ᴱ (A &ₐ ⊤ₐ) :=
  .ampR (.id rfl A) .topR

end General

/-! ### Linear logic with `!` as an instance -/

/-- Two modes: `L` (linear) and `U` (unrestricted), with `L < U`. -/
inductive LU
  | L
  | U
  deriving DecidableEq

namespace LU

instance : AdjointModes LU where
  le a b := a = L ∨ b = U
  le_refl a := by cases a <;> simp
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  σ
    | L => ∅
    | U => Set.univ
  σ_mono {m k} h := by
    cases m <;> cases k
    all_goals first
      | exact fun _ h => h
      | exact Set.empty_subset _
      | exact absurd h (by simp)

theorem le_def {a b : LU} : a ≤ b ↔ a = L ∨ b = U := Iff.rfl

theorem L_le_U : L ≤ U := Or.inl rfl

theorem not_U_le_L : ¬ U ≤ L := by simp [le_def]

theorem σ_U : σ U = Set.univ := rfl

/-- The exponential `!A := ↓ᵁₗ ↑ᵁₗ A`. -/
def bang (A : Prp L) : Prp L := .down L_le_U (.up L_le_U A)

/-- Contraction for `!`: `!A ⊢ !A ⊗ !A`. -/
example (A : Prp L) : ({⟨L, bang A⟩} : Ctx LU) ⊩ᴱ (bang A ⊗ bang A) := by
  have d : ({⟨U, .up L_le_U A⟩} : Ctx LU) ⊩ᴱ bang A := .downR (by simp) (.id rfl _)
  refine .downL (.contract (by simp [σ_U]) ((Deriv.tensorR d d).cast (by ctx_eq)))

/-- Weakening for `!`: `!A ⊢ 1`. -/
example (A : Prp L) : ({⟨L, bang A⟩} : Ctx LU) ⊩ᴱ (𝟏 : Prp L) :=
  .downL (.weaken (by simp [σ_U]) .oneR)

/-- Dereliction: `!A ⊢ A`. -/
example (A : Prp L) : ({⟨L, bang A⟩} : Ctx LU) ⊩ᴱ A :=
  .downL (.upL le_rfl (.id rfl A))

/-- Example 1: the left premise `A_L ⊢ ↑ᵁₗ A_L` of the bogus proof of `A_L ⊢ A_L ⊗ A_L` violates
independence. -/
example (A : Prp L) : ¬ WellFormed ({⟨L, A⟩} : Ctx LU) U := by
  simp [WellFormed, not_U_le_L]

end LU

end AdjointLogic
