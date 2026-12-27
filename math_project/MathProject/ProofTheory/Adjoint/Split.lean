import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.Group.Multiset
import MathProject.ProofTheory.Adjoint.Formula

/-!
# Context Multiplicity (`Multiset.replicate`) and Splitting (`splitReplicate`)
-/

open Multiset

variable {M : Type} [Preorder M] [HasOperator M]
variable {𝒜 : MFormula M} {Γ Φ₁ Φ₂ : Multiset (MFormula M)}

private lemma le_count_add_of_replicate_eq [DecidableEq M] {n : ℕ}
  (h : Φ₁ + Φ₂ = replicate n 𝒜 + Γ) :
  n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := by
  have h𝒜 := congrArg (count 𝒜) h
  simp [count_add] at h𝒜
  omega

/-- If `φ ::ₘ Δ = replicate n 𝒜 + Γ` with `φ ≠ 𝒜`, then `φ` comes from `Γ`:
`Γ = φ ::ₘ Γ.erase φ` and `Δ = replicate n 𝒜 + Γ.erase φ`. -/
lemma replicate_eq_cons_of_ne [DecidableEq M] {n : ℕ} {φ : MFormula M} {Δ : Multiset (MFormula M)}
  (h : φ ::ₘ Δ = replicate n 𝒜 + Γ) (hne : φ ≠ 𝒜) :
  Γ = φ ::ₘ Γ.erase φ ∧ Δ = replicate n 𝒜 + Γ.erase φ := by
  have hmem : φ ∈ Γ := by
    have hcount := congrArg (count φ) h
    simp [count_add, count_replicate, hne.symm] at hcount
    exact count_pos.mp (by omega)
  have hΓ : Γ = φ ::ₘ Γ.erase φ := (cons_erase hmem).symm
  refine ⟨hΓ, (cons_inj_right φ).mp ?_⟩
  rw [← add_cons, ← hΓ, h]

/-- Result of splitting `Φ₁ + Φ₂ = replicate n 𝒜 + Γ` across `Φ₁` and `Φ₂`. -/
structure ReplicateSplit (n : ℕ) (𝒜 : MFormula M) (Γ Φ₁ Φ₂ : Multiset (MFormula M)) where
  i : ℕ
  j : ℕ
  Γ₁' : Multiset (MFormula M)
  Γ₂' : Multiset (MFormula M)
  add_eq : i + j = n
  eq_left : Φ₁ = replicate i 𝒜 + Γ₁'
  eq_right : Φ₂ = replicate j 𝒜 + Γ₂'
  eq_antecedent : Γ = Γ₁' + Γ₂'

/-- Computably splits `Φ₁ + Φ₂ = replicate n 𝒜 + Γ` into `i + j = n`,
`Φ₁ = replicate i 𝒜 + Γ₁'`, `Φ₂ = replicate j 𝒜 + Γ₂'`, and `Γ = Γ₁' + Γ₂'`. -/
def splitReplicate [DecidableEq M] {n : ℕ} (h : Φ₁ + Φ₂ = replicate n 𝒜 + Γ) :
  ReplicateSplit n 𝒜 Γ Φ₁ Φ₂ :=
  let i := min n (Φ₁.count 𝒜)
  let j := n - i
  have hle : n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := le_count_add_of_replicate_eq h
  have hij : i + j = n := by dsimp only [i, j]; omega
  have eqL : Φ₁ = replicate i 𝒜 + (Φ₁ - replicate i 𝒜) := by
    rw [add_comm, Multiset.sub_add_cancel
      (le_count_iff_replicate_le.mp (by dsimp only [i]; omega))]
  have eqR : Φ₂ = replicate j 𝒜 + (Φ₂ - replicate j 𝒜) := by
    rw [add_comm, Multiset.sub_add_cancel
      (le_count_iff_replicate_le.mp (by dsimp only [i, j]; omega))]
  { i := i
    j := j
    Γ₁' := Φ₁ - replicate i 𝒜
    Γ₂' := Φ₂ - replicate j 𝒜
    add_eq := hij
    eq_left := eqL
    eq_right := eqR
    eq_antecedent := by
      have hsum : replicate n 𝒜 + Γ =
          replicate n 𝒜 + ((Φ₁ - replicate i 𝒜) + (Φ₂ - replicate j 𝒜)) := calc
        replicate n 𝒜 + Γ = Φ₁ + Φ₂ := h.symm
        _ = (replicate i 𝒜 + (Φ₁ - replicate i 𝒜)) +
            (replicate j 𝒜 + (Φ₂ - replicate j 𝒜)) :=
          congrArg₂ (· + ·) eqL eqR
        _ = (replicate i 𝒜 + replicate j 𝒜) +
            ((Φ₁ - replicate i 𝒜) + (Φ₂ - replicate j 𝒜)) := by ac_rfl
        _ = replicate n 𝒜 +
            ((Φ₁ - replicate i 𝒜) + (Φ₂ - replicate j 𝒜)) := by
          rw [← replicate_add, hij]
      exact Multiset.ext.mpr fun a => by
        have ha := congrArg (count a) hsum
        simp only [count_add] at ha ⊢
        omega }

/-- If `(l : Multiset _) = replicate n 𝒜 + Γ`,
then `(l.diff (List.replicate n 𝒜) : Multiset _) = Γ`. -/
lemma coe_diff_replicate [DecidableEq M] {n : ℕ} {l : List (MFormula M)}
  (h : (l : Multiset (MFormula M)) = replicate n 𝒜 + Γ) :
  (l.diff (List.replicate n 𝒜) : Multiset (MFormula M)) = Γ := by
  rw [← coe_sub, coe_replicate, h, add_comm, Multiset.add_sub_cancel_right]
