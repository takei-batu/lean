import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Formula

/-!
# Declaration of Independence (`DoI`, `≥ₘ`)

Multiset-based Declaration of Independence (`Γ ≥ₘ k ↔ ∀ 𝒜 ∈ Γ, 𝒜.mode ≥ k`)
and its constructive algebraic lemmas, shared across Adjoint Logic calculi.
-/

open scoped Multiset

variable {M : Type} [Preorder M] [HasOperator M]

/-- Declaration of independence on `Multiset`: `Γ ≥ₘ k ↔ ∀ 𝒜 ∈ Γ, 𝒜.mode ≥ k`. -/
def DoI (Γ : Multiset (MFormula M)) (k : M) : Prop :=
  ∀ 𝒜 ∈ Γ, 𝒜.mode ≥ k

infix:50 " ≥ₘ " => DoI

namespace DoI

variable {m k : M} {φ : MFormula M} {Γ Γ₁ Γ₂ : Multiset (MFormula M)}

@[simp]
lemma zero : (0 : Multiset (MFormula M)) ≥ₘ m :=
  fun x hx => absurd hx (Multiset.notMem_zero x)

lemma of_singleton (h : ({φ} : Multiset (MFormula M)) ≥ₘ m) : φ.mode ≥ m :=
  h φ (Multiset.mem_singleton_self φ)

lemma singleton (hφ : φ.mode ≥ m) : ({φ} : Multiset (MFormula M)) ≥ₘ m := by
  intro x hx
  rw [Multiset.mem_singleton.mp hx]
  exact hφ

@[simp]
lemma singleton_iff : ({φ} : Multiset (MFormula M)) ≥ₘ m ↔ φ.mode ≥ m :=
  ⟨of_singleton, singleton⟩

lemma head (h : (φ ::ₘ Γ) ≥ₘ m) : φ.mode ≥ m :=
  h φ (Multiset.mem_cons_self φ Γ)

lemma of_cons (h : (φ ::ₘ Γ) ≥ₘ m) : Γ ≥ₘ m :=
  fun x hx => h x (Multiset.mem_cons_of_mem hx)

lemma cons (hφ : φ.mode ≥ m) (hΓ : Γ ≥ₘ m) : (φ ::ₘ Γ) ≥ₘ m := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact hφ
  · exact hΓ x hx

@[simp]
lemma cons_iff : (φ ::ₘ Γ) ≥ₘ m ↔ φ.mode ≥ m ∧ Γ ≥ₘ m :=
  ⟨fun h => ⟨h.head, h.of_cons⟩, fun ⟨hφ, hΓ⟩ => cons hφ hΓ⟩

lemma of_add_left (h : (Γ₁ + Γ₂) ≥ₘ m) : Γ₁ ≥ₘ m :=
  fun x hx => h x (Multiset.mem_add.mpr (Or.inl hx))

lemma of_add_right (h : (Γ₁ + Γ₂) ≥ₘ m) : Γ₂ ≥ₘ m :=
  fun x hx => h x (Multiset.mem_add.mpr (Or.inr hx))

lemma add (h₁ : Γ₁ ≥ₘ m) (h₂ : Γ₂ ≥ₘ m) : (Γ₁ + Γ₂) ≥ₘ m := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

@[simp]
lemma add_iff : (Γ₁ + Γ₂) ≥ₘ m ↔ Γ₁ ≥ₘ m ∧ Γ₂ ≥ₘ m :=
  ⟨fun h => ⟨h.of_add_left, h.of_add_right⟩, fun ⟨h₁, h₂⟩ => h₁.add h₂⟩

lemma refl : ({φ} : Multiset (MFormula M)) ≥ₘ φ.mode :=
  singleton le_rfl

lemma trans (h : Γ ≥ₘ m) (hmk : m ≥ k) : Γ ≥ₘ k :=
  fun x hx => le_trans hmk (h x hx)

end DoI
