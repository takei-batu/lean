import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Mode
import MathProject.ProofTheory.Adjoint.Formula

/-!
# Context Multiplicity (`cons_n`) and Splitting (`splitConsN`)
-/

open scoped Multiset

variable {M : Type} [Preorder M] [HasOperator M]
variable {𝒜 : MFormula M} {Γ Γ₁ Γ₂ Φ Φ₁ Φ₂ : Multiset (MFormula M)}

/-- Prepend `n` copies of `𝒜` to a multiset context `Γ`. -/
@[reducible, simp]
def cons_n (n : ℕ) (𝒜 : MFormula M) (Γ : Multiset (MFormula M)) : Multiset (MFormula M) :=
  match n with
  | 0 => Γ
  | n + 1 => 𝒜 ::ₘ cons_n n 𝒜 Γ

theorem cons_n_zero {n : ℕ} : cons_n n 𝒜 Γ = 0 → Γ = 0 := by
  intro h
  match n with
  | 0 => simp only [cons_n] at h; assumption
  | n + 1 => simp only [cons_n, Multiset.cons_ne_zero] at h

lemma cons_n_inj_right {n : ℕ} : cons_n n 𝒜 Γ₁ = cons_n n 𝒜 Γ₂ ↔ Γ₁ = Γ₂ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cons_n, Multiset.cons_inj_right, ih]

lemma cons_n_cons {n : ℕ} {φ : MFormula M} :
  φ ::ₘ cons_n n 𝒜 Γ = cons_n n 𝒜 (φ ::ₘ Γ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [cons_n]
    rw [Multiset.cons_swap, ih]

lemma cons_n_cons₂ {n : ℕ} {φ₁ φ₂ : MFormula M} :
  φ₁ ::ₘ φ₂ ::ₘ cons_n n 𝒜 Γ = cons_n n 𝒜 (φ₁ ::ₘ φ₂ ::ₘ Γ) := by
  rw [cons_n_cons (φ := φ₂), cons_n_cons (φ := φ₁)]

lemma cons_n_add (i j : ℕ) (𝒜 : MFormula M) (Γ₁ Γ₂ : Multiset (MFormula M)) :
  cons_n i 𝒜 Γ₁ + cons_n j 𝒜 Γ₂ = cons_n (i + j) 𝒜 (Γ₁ + Γ₂) := by
  induction i with
  | zero =>
    induction j with
    | zero => simp only [cons_n]
    | succ j ih => simp only [cons_n, Multiset.add_cons, ih, Nat.zero_add, Nat.add_eq]
  | succ i ih =>
    simp only [cons_n, Multiset.cons_add, ih, Nat.succ_add, Nat.succ_eq_add_one]

@[local simp]
private lemma count_cons_n_self [DecidableEq M] {n : ℕ} :
  Multiset.count 𝒜 (cons_n n 𝒜 Γ) = Multiset.count 𝒜 Γ + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [cons_n, ih]; omega

@[local simp]
private lemma count_cons_n_of_ne [DecidableEq M] {n : ℕ} {x : MFormula M} (h : x ≠ 𝒜) :
  Multiset.count x (cons_n n 𝒜 Γ) = Multiset.count x Γ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cons_n, Multiset.count_cons_of_ne h, ih]

private lemma cons_n_sub_cancel [DecidableEq M] {k : ℕ} (hk : k ≤ Φ.count 𝒜) :
  cons_n k 𝒜 (Φ - cons_n k 𝒜 0) = Φ := by
  ext x
  by_cases hx : x = 𝒜
  · subst x; simp; omega
  · simp [hx]

private lemma le_count_add_of_cons_n_eq [DecidableEq M] {n : ℕ} (h : Φ₁ + Φ₂ = cons_n n 𝒜 Γ) :
  n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := by
  have h𝒜 := congrArg (Multiset.count 𝒜) h
  simp at h𝒜
  omega

/-- If `φ ::ₘ Δ = cons_n n 𝒜 Γ` with `φ ≠ 𝒜`, then `φ` comes from `Γ`:
`Γ = φ ::ₘ Γ.erase φ` and `Δ = cons_n n 𝒜 (Γ.erase φ)`. -/
lemma cons_n_eq_cons_of_ne [DecidableEq M] {n : ℕ} {φ : MFormula M} {Δ : Multiset (MFormula M)}
  (h : φ ::ₘ Δ = cons_n n 𝒜 Γ) (hne : φ ≠ 𝒜) :
  Γ = φ ::ₘ Γ.erase φ ∧ Δ = cons_n n 𝒜 (Γ.erase φ) := by
  have hmem : φ ∈ Γ := by
    have hcount := congrArg (Multiset.count φ) h
    simp [hne] at hcount
    exact Multiset.count_pos.mp (by omega)
  have hΓ : Γ = φ ::ₘ Γ.erase φ := (Multiset.cons_erase hmem).symm
  refine ⟨hΓ, (Multiset.cons_inj_right φ).mp ?_⟩
  rw [cons_n_cons, ← hΓ, h]

/-- Result of splitting `Φ₁ + Φ₂ = cons_n n 𝒜 Γ` across `Φ₁` and `Φ₂`. -/
structure ConsNSplit (n : ℕ) (𝒜 : MFormula M) (Γ Φ₁ Φ₂ : Multiset (MFormula M)) where
  i : ℕ
  j : ℕ
  Γ₁' : Multiset (MFormula M)
  Γ₂' : Multiset (MFormula M)
  add_eq : i + j = n
  eq_left : Φ₁ = cons_n i 𝒜 Γ₁'
  eq_right : Φ₂ = cons_n j 𝒜 Γ₂'
  eq_ctx : Γ = Γ₁' + Γ₂'

/-- Computably splits `Φ₁ + Φ₂ = cons_n n 𝒜 Γ` into `i + j = n`,
`Φ₁ = cons_n i 𝒜 Γ₁'`, `Φ₂ = cons_n j 𝒜 Γ₂'`, and `Γ = Γ₁' + Γ₂'`. -/
def splitConsN [DecidableEq M] {n : ℕ} (h : Φ₁ + Φ₂ = cons_n n 𝒜 Γ) :
  ConsNSplit n 𝒜 Γ Φ₁ Φ₂ :=
  let i := min n (Φ₁.count 𝒜)
  let j := n - i
  have hle : n ≤ Φ₁.count 𝒜 + Φ₂.count 𝒜 := le_count_add_of_cons_n_eq h
  have hij : i + j = n := by dsimp only [i, j]; omega
  have eqL : Φ₁ = cons_n i 𝒜 (Φ₁ - cons_n i 𝒜 0) :=
    (cons_n_sub_cancel (by dsimp only [i]; omega)).symm
  have eqR : Φ₂ = cons_n j 𝒜 (Φ₂ - cons_n j 𝒜 0) :=
    (cons_n_sub_cancel (by dsimp only [i, j]; omega)).symm
  { i := i
    j := j
    Γ₁' := Φ₁ - cons_n i 𝒜 0
    Γ₂' := Φ₂ - cons_n j 𝒜 0
    add_eq := hij
    eq_left := eqL
    eq_right := eqR
    eq_ctx := (cons_n_inj_right (n := n) (𝒜 := 𝒜)).mp <| calc
      cons_n n 𝒜 Γ = Φ₁ + Φ₂ := h.symm
      _ = cons_n i 𝒜 (Φ₁ - cons_n i 𝒜 0) + cons_n j 𝒜 (Φ₂ - cons_n j 𝒜 0) :=
        congrArg₂ (· + ·) eqL eqR
      _ = cons_n (i + j) 𝒜 ((Φ₁ - cons_n i 𝒜 0) + (Φ₂ - cons_n j 𝒜 0)) := cons_n_add ..
      _ = cons_n n 𝒜 ((Φ₁ - cons_n i 𝒜 0) + (Φ₂ - cons_n j 𝒜 0)) := by rw [hij] }
