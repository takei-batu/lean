import AI_SANDBOX.AdjointLogic2.ADJE

/-!
# Admissibility of multicut in ADJᴱ (Theorem 1) and cut elimination (Theorem 2)

We prove

`Ψ₁ ≥ m ≥ k,  n ∈ μ(m),  Ψ₁ ⊩ᴱ Aₘ,  Ψ₂, Aₘⁿ ⊩ᴱ Cₖ  ⟹  Ψ₁, Ψ₂ ⊩ᴱ Cₖ`

by induction on the lexicographically ordered triple `(Aₘ, 𝒟, ℰ)`:

* outer induction on the size of the cut formula `Aₘ` (`cutOK_of_size`);
* then induction on `𝒟` (`stepD`): if `𝒟` ends in an identity we conclude directly
  (`idCut`); if it ends in a structural or left rule we commute the cut past it;
  if it ends in a right rule we go on to `ℰ`;
* induction on `ℰ` (`cutE`), assuming `𝒟` ends in a right rule. The commuting cases
  (the principal formula of `ℰ` is not a copy of `Aₘ`) and principal structural cases
  (weakening/contraction of a copy of `Aₘ`) use the induction hypothesis on the premises
  of `ℰ`. In a principal connective case, the induction hypothesis on `ℰ` first removes the
  *other* copies of `Aₘ` (producing extra copies of `Ψ₁`, recorded by `cp Ψ₁ i`). The
  remaining single cut is then reduced to cuts on subformulas. That reduction is the
  hypothesis `hprin : Prin Ψ₁ A`, which `stepD` proves from the right rule ending `𝒟`
  and the induction hypothesis on smaller formulas. Excess copies of `Ψ₁` are removed by
  contraction (`absorb`, `combine2`, `absorb2`).

When `n = 0` the multicut is a weakening of `Ψ₁`. This is admissible because
`W ∈ σ(m) ⊆ σ(Ψ₁)` (monotonicity of `σ`).
-/

universe u

namespace AdjointLogic

variable {M : Type u} [AdjointModes M]

local notation "rep" => Multiset.replicate

/-! ### Multiset lemmas -/

section MultisetLemmas

variable {α : Type*}

/-- If `x, Γ = aⁿ, Ψ` then either `x ∈ Ψ`, or `x` is one of the copies of `a`. -/
theorem cons_eq_rep_add {x a : α} {Γ Ψ : Multiset α} {n : ℕ}
    (h : x ::ₘ Γ = rep n a + Ψ) :
    (∃ Ψ', Ψ = x ::ₘ Ψ' ∧ Γ = rep n a + Ψ') ∨
      (x = a ∧ ∃ n', n = n' + 1 ∧ Γ = rep n' a + Ψ) := by
  by_cases hx : x ∈ Ψ
  · obtain ⟨Ψ', rfl⟩ := Multiset.exists_cons_of_mem hx
    left
    refine ⟨Ψ', rfl, ?_⟩
    rw [Multiset.add_cons] at h
    exact (Multiset.cons_inj_right x).mp h
  · right
    have hmem : x ∈ rep n a + Ψ := by rw [← h]; simp
    rcases Multiset.mem_add.mp hmem with hr | hΨ
    · obtain ⟨hn, rfl⟩ := Multiset.mem_replicate.mp hr
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine ⟨rfl, n', rfl, ?_⟩
      rw [Multiset.replicate_succ, Multiset.cons_add] at h
      exact (Multiset.cons_inj_right x).mp h
    · exact absurd hΨ hx

theorem zero_eq_rep_add {a : α} {Ψ : Multiset α} {n : ℕ} (h : (0 : Multiset α) = rep n a + Ψ) :
    n = 0 ∧ Ψ = 0 := by
  have hc := congrArg Multiset.card h
  simp only [Multiset.card_zero, Multiset.card_add, Multiset.card_replicate] at hc
  exact ⟨by omega, Multiset.card_eq_zero.mp (by omega)⟩

/-- Splitting the copies of `a` between the two parts of a context `Φ₁, Φ₂`. -/
theorem add_eq_rep_add {a : α} : ∀ {Φ₁ Φ₂ Ψ : Multiset α} {n : ℕ},
    Φ₁ + Φ₂ = rep n a + Ψ →
    ∃ i j Δ₁ Δ₂, n = i + j ∧ Φ₁ = rep i a + Δ₁ ∧ Φ₂ = rep j a + Δ₂ ∧ Ψ = Δ₁ + Δ₂ := by
  intro Φ₁
  induction Φ₁ using Multiset.induction_on with
  | empty =>
    intro Φ₂ Ψ n h
    exact ⟨0, n, 0, Ψ, by simp, by simp, by simpa using h, by simp⟩
  | cons x Φ₁ ih =>
    intro Φ₂ Ψ n h
    rw [Multiset.cons_add] at h
    rcases cons_eq_rep_add h with ⟨Ψ', rfl, h'⟩ | ⟨rfl, n', rfl, h'⟩
    · obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨i, j, x ::ₘ Δ₁, Δ₂, rfl, by simp [Multiset.add_cons], rfl, by simp⟩
    · obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨i + 1, j, Δ₁, Δ₂, by omega, by simp [Multiset.replicate_succ], rfl, rfl⟩

end MultisetLemmas

/-! ### Multiplicities -/

theorem W_of_zero_mem_μ {m : M} (h : 0 ∈ μ m) : StructRule.W ∈ σ m := by
  rcases h with ⟨_, h⟩ | h | ⟨h, _⟩
  · exact h
  · omega
  · omega

theorem C_of_mem_μ {m : M} {n : ℕ} (h : n ∈ μ m) (hn : 2 ≤ n) : StructRule.C ∈ σ m := by
  rcases h with ⟨rfl, _⟩ | rfl | ⟨_, h⟩
  · omega
  · omega
  · exact h

theorem mem_μ_of_le {m : M} {n i : ℕ} (h : n ∈ μ m) (hi : 0 < i) (hin : i ≤ n) : i ∈ μ m := by
  rcases Nat.eq_or_lt_of_le hin with rfl | hlt
  · exact h
  · exact mem_μ_of_contr (C_of_mem_μ h (by omega)) hi

theorem zero_or_C {m : M} {n i : ℕ} (h : n ∈ μ m) (hin : i < n) :
    i = 0 ∨ StructRule.C ∈ σ m := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (C_of_mem_μ h (by omega))

/-! ### Copies of `Ψ₁` produced by the induction hypothesis -/

/-- `cp Ψ₁ i` is `Ψ₁` if `i > 0` copies of the cut formula were cut away, and `·` otherwise. -/
def cp (Ψ₁ : Ctx M) (i : ℕ) : Ctx M := if i = 0 then 0 else Ψ₁

@[simp] theorem cp_zero (Ψ₁ : Ctx M) : cp Ψ₁ 0 = 0 := by simp [cp]

theorem cp_pos (Ψ₁ : Ctx M) {i : ℕ} (h : 0 < i) : cp Ψ₁ i = Ψ₁ := by
  simp [cp, Nat.pos_iff_ne_zero.mp h]

theorem cp_atLeast {Ψ₁ : Ctx M} {l : M} {i : ℕ} (h : 0 < i → Ψ₁ ≥ₘ l) : cp Ψ₁ i ≥ₘ l := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [cp_pos Ψ₁ hi]; exact h hi

section Absorb

variable {Ψ₁ X : Ctx M} {m k : M} {C : Prp k}

/-- Removing an extra copy of `Ψ₁` by contraction. -/
theorem absorb {i : ℕ} (hΨ₁ : Ψ₁ ≥ₘ m) (hi : i = 0 ∨ StructRule.C ∈ σ m)
    (d : Ψ₁ + (cp Ψ₁ i + X) ⊩ᴱ C) : Ψ₁ + X ⊩ᴱ C := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa using d
  · rw [cp_pos Ψ₁ hpos] at d
    have hC : StructRule.C ∈ σ m := hi.resolve_left (by omega)
    exact Deriv.contractCtx (hΨ₁.sigma_subset hC) (d.cast (by ctx_eq))

/-- Merging the copies of `Ψ₁` produced by two premises (commuting binary cases). -/
theorem combine2 {i j : ℕ} (hΨ₁ : Ψ₁ ≥ₘ m) (hpos : 0 < i + j) (hμ : i + j ∈ μ m)
    (d : cp Ψ₁ i + cp Ψ₁ j + X ⊩ᴱ C) : Ψ₁ + X ⊩ᴱ C := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [cp_zero, cp_pos Ψ₁ (by omega), zero_add] at d
    exact d
  · rw [cp_pos Ψ₁ hi] at d
    exact absorb (i := j) hΨ₁ (zero_or_C hμ (by omega)) (d.cast (by ctx_eq))

/-- Merging the copies of `Ψ₁` in the principal case of `⊸`. -/
theorem absorb2 {i j : ℕ} {Δ₁ Δ₂ : Ctx M} (hΨ₁ : Ψ₁ ≥ₘ m) (hμ : i + j + 1 ∈ μ m)
    (d : Ψ₁ + (cp Ψ₁ i + Δ₁ + (cp Ψ₁ j + Δ₂)) ⊩ᴱ C) : Ψ₁ + (Δ₁ + Δ₂) ⊩ᴱ C := by
  have d₁ := absorb (i := i) (X := Δ₁ + (cp Ψ₁ j + Δ₂)) hΨ₁ (zero_or_C hμ (by omega))
    (d.cast (by ctx_eq))
  exact absorb (i := j) hΨ₁ (zero_or_C hμ (by omega)) (d₁.cast (by ctx_eq))

end Absorb

/-- A multicut with `n` copies at an identity `𝒟 = (Aₘ ⊢ Aₘ)`. -/
theorem idCut {Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {n : ℕ} (hμ : n ∈ μ m)
    (E : rep n ⟨m, A⟩ + Ψ₂ ⊩ᴱ C) : ⟨m, A⟩ ::ₘ Ψ₂ ⊩ᴱ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .weaken (W_of_zero_mem_μ hμ) (E.cast (by simp))
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · exact E.cast (by ctx_eq)
    · exact Deriv.contractRep (n := n') (C_of_mem_μ hμ (by omega)) (E.cast (by simp))

/-! ### Principal cases -/

/-- The premises of the left rule for `Aₘ` with principal formula `Aₘ`, context `Ψ` and
succedent `Cₖ` (all cut-free). -/
inductive LeftPrem : {m : M} → Prp m → Ctx M → (k : M) → Prp k → Prop
  | lolli {m k : M} {A B : Prp m} {C : Prp k} {Φ₁ Φ₂ : Ctx M} (h : Φ₁ ≥ₘ m) :
      (Φ₁ ⊩ᴱ A) → (⟨m, B⟩ ::ₘ Φ₂ ⊩ᴱ C) → LeftPrem (A ⊸ B) (Φ₁ + Φ₂) k C
  | tensor {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (A ⊗ B) Ψ k C
  | one {m k : M} {C : Prp k} {Ψ : Ctx M} : (Ψ ⊩ᴱ C) → LeftPrem (𝟏 : Prp m) Ψ k C
  | plus {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ Ψ ⊩ᴱ C) → (⟨m, B⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (A ⊕ₐ B) Ψ k C
  | zero {m k : M} {C : Prp k} {Ψ : Ctx M} : LeftPrem (𝟎 : Prp m) Ψ k C
  | amp₁ {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (A &ₐ B) Ψ k C
  | amp₂ {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, B⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (A &ₐ B) Ψ k C
  | down {m l k : M} {h : m ≤ l} {A : Prp l} {C : Prp k} {Ψ : Ctx M} :
      (⟨l, A⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (.down h A) Ψ k C
  | up {k m l : M} {h : k ≤ m} {A : Prp k} {C : Prp l} {Ψ : Ctx M} (hl : l ≤ k) :
      (⟨k, A⟩ ::ₘ Ψ ⊩ᴱ C) → LeftPrem (.up h A) Ψ l C

/-- The principal cut of `Ψ₁ ⊩ᴱ Aₘ` (ending in a right rule) against a single left rule
on `Aₘ`. -/
def Prin (Ψ₁ : Ctx M) {m : M} (A : Prp m) : Prop :=
  ∀ (Ψ : Ctx M) (k : M) (C : Prp k), k ≤ m → LeftPrem A Ψ k C → Ψ₁ + Ψ ⊩ᴱ C

/-- Using the induction hypothesis on a premise of `ℰ` to remove `i` copies of `Aₘ`. -/
theorem removeCopies {Ψ₁ Γ Δ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {i : ℕ}
    (E : Γ ⊩ᴱ C)
    (ih : ∀ {n : ℕ} {Ψ₂ : Ctx M}, Γ = rep n ⟨m, A⟩ + Ψ₂ → 0 < n → n ∈ μ m → k ≤ m →
      Ψ₁ + Ψ₂ ⊩ᴱ C)
    (hΓ : Γ = rep i ⟨m, A⟩ + Δ) (hμ : 0 < i → i ∈ μ m) (hk : 0 < i → k ≤ m) :
    cp Ψ₁ i + Δ ⊩ᴱ C := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [cp_zero, zero_add]
    exact E.cast (by rw [hΓ]; simp)
  · rw [cp_pos Ψ₁ hi]
    exact ih hΓ hi (hμ hi) (hk hi)

/-! ### Induction on `ℰ` -/

/-- Multicut with `n > 0` copies, by induction on `ℰ`, given the principal case `hprin`. -/
theorem cutE {Ψ₁ : Ctx M} {m : M} {A : Prp m} (hΨ₁ : Ψ₁ ≥ₘ m) (D : Ψ₁ ⊩ᴱ A)
    (hprin : Prin Ψ₁ A) {Γ : Ctx M} {k : M} {C : Prp k} (E : Γ ⊩ᴱ C) :
    ∀ {n : ℕ} {Ψ₂ : Ctx M}, Γ = rep n ⟨m, A⟩ + Ψ₂ → 0 < n → n ∈ μ m → k ≤ m →
      Ψ₁ + Ψ₂ ⊩ᴱ C := by
  induction E with
  | idAtom p =>
    intro n Ψ₂ heq hn _ _
    rcases cons_eq_rep_add (Γ := 0) heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨hx, n', rfl, hΓ⟩
    · exact absurd (zero_eq_rep_add hΓ).1 (by omega)
    · obtain ⟨-, rfl⟩ := zero_eq_rep_add hΓ
      cases hx
      simpa using D
  | id _ B =>
    intro n Ψ₂ heq hn _ _
    rcases cons_eq_rep_add (Γ := 0) heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨hx, n', rfl, hΓ⟩
    · exact absurd (zero_eq_rep_add hΓ).1 (by omega)
    · obtain ⟨-, rfl⟩ := zero_eq_rep_add hΓ
      cases hx
      simpa using D
  | cut hc => cases hc
  | @weaken Ψ m' k' B C' hW E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · exact Deriv.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.weaken hW (ih rfl hn hμ hk))
    · cases hx
      rcases Nat.eq_zero_or_pos n' with rfl | hn'
      · exact Deriv.weakenCtx (hΨ₁.sigma_subset hW) (E₁.cast (by simp))
      · exact ih rfl hn' (mem_μ_of_le hμ hn' (by omega)) hk
  | @contract Ψ m' k' B C' hC E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.contract hC (X.cast (by ctx_eq)))
    · cases hx
      exact ih (n := n' + 1 + 1) (by ctx_eq) (by omega) (mem_μ_of_contr hC (by omega)) hk
  | plusR₁ _ ih =>
    intro n Ψ₂ heq hn hμ hk
    exact .plusR₁ (ih heq hn hμ hk)
  | plusR₂ _ ih =>
    intro n Ψ₂ heq hn hμ hk
    exact .plusR₂ (ih heq hn hμ hk)
  | @plusL Ψ m' k' B B' C' E₁ E₂ ih₁ ih₂ =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X₁ := ih₁ (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      have X₂ := ih₂ (Ψ₂ := ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨_, B ⊕ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.plusL (X₁.cast (by ctx_eq)) (X₂.cast (by ctx_eq)))
    · cases hx
      have F₁ := removeCopies E₁ ih₁ (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.plus (F₁.cast (by ctx_eq)) (F₂.cast (by ctx_eq))))
  | @zeroL Ψ m' k' C' =>
    intro n Ψ₂ heq _ _ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, _⟩ | ⟨hx, _⟩
    · exact Deriv.cast (Ψ := ⟨m', 𝟎⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) .zeroL
    · cases hx
      exact hprin _ _ _ hk .zero
  | ampR _ _ ih₁ ih₂ =>
    intro n Ψ₂ heq hn hμ hk
    exact .ampR (ih₁ heq hn hμ hk) (ih₂ heq hn hμ hk)
  | @ampL₁ Ψ m' k' B B' C' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.ampL₁ (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.amp₁ (F.cast (by ctx_eq))))
  | @ampL₂ Ψ m' k' B B' C' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.ampL₂ (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.amp₂ (F.cast (by ctx_eq))))
  | topR =>
    intro _ _ _ _ _ _
    exact .topR
  | @tensorR Φ₁ Φ₂ m' B B' E₁ E₂ ih₁ ih₂ =>
    intro n Ψ₂ heq hn hμ hk
    obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := add_eq_rep_add heq
    have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
    have F₂ := removeCopies E₂ ih₂ rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
    exact combine2 (i := i) (j := j) hΨ₁ hn hμ ((Deriv.tensorR F₁ F₂).cast (by ctx_eq))
  | @tensorL Ψ m' k' B B' C' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨_, B ⊗ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.tensorL (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.tensor (F.cast (by ctx_eq))))
  | @lolliR Ψ m' B B' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    subst heq
    have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq) hn hμ hk
    exact .lolliR (X.cast (by ctx_eq))
  | @lolliL Φ₁ Φ₂ m' k' B B' C' h E₁ E₂ ih₁ ih₂ =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨hx, n', rfl, hΓ⟩
    · obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := add_eq_rep_add hΓ
      have him : 0 < i → m' ≤ m := fun hi => by
        have h' := h
        simp only [Ctx.atLeast_add, Ctx.atLeast_replicate] at h'
        exact h'.1.resolve_left (by omega)
      have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega)) him
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Δ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have hF₁ : (cp Ψ₁ i + Δ₁) ≥ₘ m' := by
        simp only [Ctx.atLeast_add] at h ⊢
        exact ⟨cp_atLeast (fun hi => hΨ₁.trans (him hi)), h.2⟩
      have X := Deriv.lolliL hF₁ F₁ (F₂.cast (Ψ' := ⟨_, B'⟩ ::ₘ (cp Ψ₁ j + Δ₂)) (by ctx_eq))
      exact combine2 (i := i) (j := j) hΨ₁ hn hμ (X.cast (by ctx_eq))
    · cases hx
      obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := add_eq_rep_add hΓ
      have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => le_rfl)
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Δ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have hF₁ : (cp Ψ₁ i + Δ₁) ≥ₘ m := by
        simp only [Ctx.atLeast_add] at h ⊢
        exact ⟨cp_atLeast (fun _ => hΨ₁), h.2⟩
      exact absorb2 (i := i) (j := j) hΨ₁ hμ
        (hprin _ _ _ hk (.lolli hF₁ F₁ (F₂.cast (Ψ' := ⟨_, B'⟩ ::ₘ (cp Ψ₁ j + Δ₂)) (by ctx_eq))))
  | oneR =>
    intro n Ψ₂ heq hn _ _
    exact absurd (zero_eq_rep_add heq).1 (by omega)
  | @oneL Ψ m' k' C' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · exact Deriv.cast (Ψ := ⟨m', 𝟏⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.oneL (ih rfl hn hμ hk))
    · cases hx
      have F := removeCopies E₁ ih rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega)) (hprin _ _ _ hk (.one F))
  | @downR Ψ m' l hml B h E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    subst heq
    simp only [Ctx.atLeast_add, Ctx.atLeast_replicate] at h
    have hl : l ≤ m := h.1.resolve_left (by omega)
    exact .downR (by simp only [Ctx.atLeast_add]; exact ⟨hΨ₁.trans hl, h.2⟩) (ih rfl hn hμ hl)
  | @downL Ψ m' l k' hml B C' E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨m', .down hml B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.downL (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.down (F.cast (by ctx_eq))))
  | @upR Ψ k'' m' hkm B E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    exact .upR (ih heq hn hμ (le_trans hkm hk))
  | @upL Ψ k'' m' l hkm B C' hlk E₁ ih =>
    intro n Ψ₂ heq hn hμ hk
    rcases cons_eq_rep_add heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨hx, n', rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact Deriv.cast (Ψ := ⟨m', .up hkm B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.upL hlk (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.up hlk (F.cast (by ctx_eq))))

/-- `cutE` extended to `n = 0` (a weakening of `Ψ₁`). -/
theorem cutE' {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {n : ℕ}
    (hΨ₁ : Ψ₁ ≥ₘ m) (D : Ψ₁ ⊩ᴱ A) (hprin : Prin Ψ₁ A) (hμ : n ∈ μ m) (hk : k ≤ m)
    (E : rep n ⟨m, A⟩ + Ψ₂ ⊩ᴱ C) : Ψ₁ + Ψ₂ ⊩ᴱ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Deriv.weakenCtx (hΨ₁.sigma_subset (W_of_zero_mem_μ hμ)) (E.cast (by simp))
  · exact cutE hΨ₁ D hprin E rfl hn hμ hk

/-! ### Induction on `𝒟` -/

/-- Size of a proposition (the induction measure on cut formulas). -/
def Prp.size : {m : M} → Prp m → ℕ
  | _, .atom _ => 1
  | _, .lolli A B => A.size + B.size + 1
  | _, .tensor A B => A.size + B.size + 1
  | _, .one => 1
  | _, .plus A B => A.size + B.size + 1
  | _, .zero => 1
  | _, .amp A B => A.size + B.size + 1
  | _, .top => 1
  | _, .up _ A => A.size + 1
  | _, .down _ A => A.size + 1

/-- Multicut admissibility for a fixed cut formula `Aₘ`. -/
structure CutOK {m : M} (A : Prp m) : Prop where
  run : ∀ {Ψ₁ Ψ₂ : Ctx M} {k : M} {n : ℕ} {C : Prp k}, Ψ₁ ≥ₘ m → k ≤ m → n ∈ μ m →
    (Ψ₁ ⊩ᴱ A) → (rep n ⟨m, A⟩ + Ψ₂ ⊩ᴱ C) → Ψ₁ + Ψ₂ ⊩ᴱ C

/-- A single cut (`n = 1`) from `CutOK`. -/
theorem CutOK.cut1 {m k : M} {A : Prp m} {C : Prp k} {Ψ₁ Ψ₂ : Ctx M} (h : CutOK A)
    (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) (d : Ψ₁ ⊩ᴱ A) (e : ⟨m, A⟩ ::ₘ Ψ₂ ⊩ᴱ C) : Ψ₁ + Ψ₂ ⊩ᴱ C :=
  h.run h₁ h₂ (one_mem_μ m) d (e.cast (by simp))

/-- Multicut, by induction on `𝒟`, assuming admissibility for all smaller cut formulas. -/
theorem stepD {Ψ₁ : Ctx M} {m : M} {A : Prp m} (D : Ψ₁ ⊩ᴱ A) :
    (∀ {l : M} (B : Prp l), B.size < A.size → CutOK B) → Ψ₁ ≥ₘ m →
    ∀ {n : ℕ} {Ψ₂ : Ctx M} {k : M} {C : Prp k}, n ∈ μ m → k ≤ m →
      (rep n ⟨m, A⟩ + Ψ₂ ⊩ᴱ C) → Ψ₁ + Ψ₂ ⊩ᴱ C := by
  induction D with
  -- identity cases
  | idAtom p =>
    intro _ _ n Ψ₂ k C hμ _ E
    exact (idCut hμ E).cast (by ctx_eq)
  | id _ B =>
    intro _ _ n Ψ₂ k C hμ _ E
    exact (idCut hμ E).cast (by ctx_eq)
  | cut hc => cases hc
  -- commuting cases: `Aₘ` is not principal in `𝒟`
  | @weaken Ψ m' k' B A' hW D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    simp only [Ctx.atLeast_cons] at hΨ₁
    exact Deriv.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.weaken hW (ih ihA hΨ₁.2 hμ hk E))
  | @contract Ψ m' k' B A' hC D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.1, hΨ₁.2⟩)
      hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.contract hC (X.cast (by ctx_eq)))
  | @plusL Ψ m' k' B B' A' D₁ D₂ ih₁ ih₂ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X₁ := ih₁ ihA (by simpa using hΨ₁) hμ hk E
    have X₂ := ih₂ ihA (by simpa using hΨ₁) hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B ⊕ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.plusL (X₁.cast (by ctx_eq)) (X₂.cast (by ctx_eq)))
  | @zeroL Ψ m' k' A' =>
    intro _ _ n Ψ₂ k C _ _ _
    exact Deriv.cast (Ψ := ⟨m', 𝟎⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) .zeroL
  | @ampL₁ Ψ m' k' B B' A' D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simpa using hΨ₁) hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.ampL₁ (X.cast (by ctx_eq)))
  | @ampL₂ Ψ m' k' B B' A' D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simpa using hΨ₁) hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.ampL₂ (X.cast (by ctx_eq)))
  | @tensorL Ψ m' k' B B' A' D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.1, hΨ₁.2⟩)
      hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B ⊗ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.tensorL (X.cast (by ctx_eq)))
  | @lolliL Φ₁ Φ₂ m' k' B B' A' h D₁ D₂ _ ih₂ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih₂ ihA
      (by simp only [Ctx.atLeast_cons, Ctx.atLeast_add] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.2.2⟩)
      hμ hk E
    exact Deriv.cast (Ψ := ⟨_, B ⊸ B'⟩ ::ₘ (Φ₁ + (Φ₂ + Ψ₂))) (by ctx_eq)
      (.lolliL h D₁ (X.cast (by ctx_eq)))
  | @oneL Ψ m' k' A' D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    simp only [Ctx.atLeast_cons] at hΨ₁
    exact Deriv.cast (Ψ := ⟨m', 𝟏⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.oneL (ih ihA hΨ₁.2 hμ hk E))
  | @downL Ψ m' l k' hml B A' D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA
      (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1.trans hml, hΨ₁.2⟩) hμ hk E
    exact Deriv.cast (Ψ := ⟨m', .down hml B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.downL (X.cast (by ctx_eq)))
  | @upL Ψ k'' m' l hkm B A' hlk D₁ ih =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hlk, hΨ₁.2⟩) hμ hk E
    exact Deriv.cast (Ψ := ⟨m', .up hkm B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.upL (hk.trans hlk) (X.cast (by ctx_eq)))
  -- `𝒟` ends in a right rule: go on to `ℰ`, providing the principal case
  | @plusR₁ Ψ m' B B' D₁ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.plusR₁ D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | plus F₁ F₂ => exact (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F₁
  | @plusR₂ Ψ m' B B' D₁ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.plusR₂ D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | plus F₁ F₂ => exact (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F₂
  | @ampR Ψ m' B B' D₁ D₂ _ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.ampR D₁ D₂) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | amp₁ F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F
    | amp₂ F => exact (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₂ F
  | topR =>
    intro _ hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ .topR ?_ hμ hk E
    -- there is no left rule for `⊤`
    intro Ψ' k' C' _ hL
    cases hL
  | @tensorR Φ₁ Φ₂ m' B B' D₁ D₂ _ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.tensorR D₁ D₂) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | tensor F =>
      simp only [Ctx.atLeast_add] at hΨ₁
      have G := (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁.1 hk' D₁ F
      have H := (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁.2 hk' D₂
        (G.cast (Ψ' := ⟨_, B'⟩ ::ₘ (Φ₁ + Ψ')) (by ctx_eq))
      exact H.cast (by ctx_eq)
  | @lolliR Ψ m' B B' D₁ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.lolliR D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | lolli hΦ₁ F₁ F₂ =>
      have G := (ihA B (by simp only [Prp.size]; omega)).cut1 hΦ₁ le_rfl F₁ D₁
      have H := (ihA B' (by simp only [Prp.size]; omega)).cut1
        (by simp only [Ctx.atLeast_add]; exact ⟨hΦ₁, hΨ₁⟩) hk' G F₂
      exact H.cast (by ctx_eq)
  | oneR =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ .oneR ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | one F => exact F.cast (by simp)
  | @downR Ψ m' l hml B h D₁ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.downR h D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | down F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 h (hk'.trans hml) D₁ F
  | @upR Ψ k'' m' hkm B D₁ _ =>
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.upR D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | up hl F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 (hΨ₁.trans hkm) hl D₁ F

/-- Multicut is admissible for every cut formula, by induction on its size. -/
theorem cutOK_of_size : ∀ (s : ℕ) {m : M} (A : Prp m), A.size < s → CutOK A
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | s + 1, _, A, h =>
    ⟨fun h₁ h₂ hμ D E => stepD D (fun B hB => cutOK_of_size s B (by omega)) h₁ hμ h₂ E⟩

/-- **Theorem 1 (Admissibility of multicut in ADJᴱ).** -/
theorem multicutAdmissible : MulticutAdmissible M :=
  fun h₁ h₂ hμ D E => (cutOK_of_size _ _ (Nat.lt_succ_self _)).run h₁ h₂ hμ D E

/-- **Theorem 2 (Cut elimination for ADJᴱ).** If `Ψ ⊢ᴱ Aₘ` then `Ψ ⊩ᴱ Aₘ`. -/
theorem cutElimination : CutElimination M :=
  cutElimination_of_multicutAdmissible multicutAdmissible

end AdjointLogic
