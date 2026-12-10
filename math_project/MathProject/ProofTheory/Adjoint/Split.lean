import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.Group.Multiset
import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula

/-!
# Context Multiplicity (`Multiset.replicate`) and Splitting (`splitReplicate`)
-/

open scoped Multiset

variable {M : Type} [Preorder M] [HasOperator M]
variable {𝒜 : MFormula M} {Γ Φ₁ Φ₂ : Multiset (MFormula M)}

private lemma le_count_add_of_replicate_eq [DecidableEq M] {n : ℕ}
  (h : Φ₁ + Φ₂ = Multiset.replicate n 𝒜 + Γ) :
  n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := by
  have h𝒜 := congrArg (Multiset.count 𝒜) h
  simp [Multiset.count_add] at h𝒜
  omega

/-- If `φ ::ₘ Δ = Multiset.replicate n 𝒜 + Γ` with `φ ≠ 𝒜`, then `φ` comes from `Γ`:
`Γ = φ ::ₘ Γ.erase φ` and `Δ = Multiset.replicate n 𝒜 + Γ.erase φ`. -/
lemma replicate_eq_cons_of_ne [DecidableEq M] {n : ℕ} {φ : MFormula M} {Δ : Multiset (MFormula M)}
  (h : φ ::ₘ Δ = Multiset.replicate n 𝒜 + Γ) (hne : φ ≠ 𝒜) :
  Γ = φ ::ₘ Γ.erase φ ∧ Δ = Multiset.replicate n 𝒜 + Γ.erase φ := by
  have hmem : φ ∈ Γ := by
    have hcount := congrArg (Multiset.count φ) h
    simp [Multiset.count_add, Multiset.count_replicate, hne.symm] at hcount
    exact Multiset.count_pos.mp (by omega)
  have hΓ : Γ = φ ::ₘ Γ.erase φ := (Multiset.cons_erase hmem).symm
  refine ⟨hΓ, (Multiset.cons_inj_right φ).mp ?_⟩
  rw [← Multiset.add_cons, ← hΓ, h]

/-- Result of splitting `Φ₁ + Φ₂ = Multiset.replicate n 𝒜 + Γ` across `Φ₁` and `Φ₂`. -/
structure ReplicateSplit (n : ℕ) (𝒜 : MFormula M) (Γ Φ₁ Φ₂ : Multiset (MFormula M)) where
  i : ℕ
  j : ℕ
  Γ₁' : Multiset (MFormula M)
  Γ₂' : Multiset (MFormula M)
  add_eq : i + j = n
  eq_left : Φ₁ = Multiset.replicate i 𝒜 + Γ₁'
  eq_right : Φ₂ = Multiset.replicate j 𝒜 + Γ₂'
  eq_ctx : Γ = Γ₁' + Γ₂'

/-- Computably splits `Φ₁ + Φ₂ = Multiset.replicate n 𝒜 + Γ` into `i + j = n`,
`Φ₁ = Multiset.replicate i 𝒜 + Γ₁'`, `Φ₂ = Multiset.replicate j 𝒜 + Γ₂'`, and `Γ = Γ₁' + Γ₂'`. -/
def splitReplicate [DecidableEq M] {n : ℕ} (h : Φ₁ + Φ₂ = Multiset.replicate n 𝒜 + Γ) :
  ReplicateSplit n 𝒜 Γ Φ₁ Φ₂ :=
  let i := min n (Φ₁.count 𝒜)
  let j := n - i
  have hle : n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := le_count_add_of_replicate_eq h
  have hij : i + j = n := by dsimp only [i, j]; omega
  have eqL : Φ₁ = Multiset.replicate i 𝒜 + (Φ₁ - Multiset.replicate i 𝒜) := by
    rw [add_comm, Multiset.sub_add_cancel
      (Multiset.le_count_iff_replicate_le.mp (by dsimp only [i]; omega))]
  have eqR : Φ₂ = Multiset.replicate j 𝒜 + (Φ₂ - Multiset.replicate j 𝒜) := by
    rw [add_comm, Multiset.sub_add_cancel
      (Multiset.le_count_iff_replicate_le.mp (by dsimp only [i, j]; omega))]
  { i := i
    j := j
    Γ₁' := Φ₁ - Multiset.replicate i 𝒜
    Γ₂' := Φ₂ - Multiset.replicate j 𝒜
    add_eq := hij
    eq_left := eqL
    eq_right := eqR
    eq_ctx := (add_right_inj (Multiset.replicate n 𝒜)).mp <| calc
      Multiset.replicate n 𝒜 + Γ = Φ₁ + Φ₂ := h.symm
      _ = (Multiset.replicate i 𝒜 + (Φ₁ - Multiset.replicate i 𝒜)) +
          (Multiset.replicate j 𝒜 + (Φ₂ - Multiset.replicate j 𝒜)) :=
        congrArg₂ (· + ·) eqL eqR
      _ = (Multiset.replicate i 𝒜 + Multiset.replicate j 𝒜) +
          ((Φ₁ - Multiset.replicate i 𝒜) + (Φ₂ - Multiset.replicate j 𝒜)) := by ac_rfl
      _ = Multiset.replicate n 𝒜 +
          ((Φ₁ - Multiset.replicate i 𝒜) + (Φ₂ - Multiset.replicate j 𝒜)) := by
        rw [← Multiset.replicate_add, hij] }
