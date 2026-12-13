import AI_SANDBOX.AdjointLogic3.Sequent

/-!
# Cut elimination for ADJᴱ

We follow Section 2.1.1 of the thesis excerpt.

* `mcut` is the admissibility of multicut (Theorem 1): from cut-free derivations
  `Ψ₁ ⊢ 𝒜` and `Ψ₂, 𝒜ⁿ ⊢ 𝒞` (with `Ψ₁ ≥ m ≥ k` and `n ∈ μ(m)`) it computes a cut-free
  derivation of `Ψ₁, Ψ₂ ⊢ 𝒞`.
* `cutElim` is cut elimination (Theorem 2): it turns any derivation into a cut-free one.

Both are ordinary (computable) functions on derivations. The induction on the
lexicographically ordered triple `(𝒜, D, E)` of the thesis becomes well-founded
recursion on `(size 𝒜, size D, size E)`.

The context of the second premise is any `Δ` with `Δ ~ Ψ₂ ++ 𝒜ⁿ` (a permutation), so
the exchange rule is handled uniformly. The recursion is split into three mutually
recursive functions:

* `mcut` analyses the last rule of `D` (identity and commuting cases for `D`);
* `mcutE` analyses the last rule of `E`, knowing that `D` ends in a right rule
  (commuting cases for `E`, principal structural cases, principal connective cases);
* `mcutOpt` cuts `c` copies, doing nothing when `c = 0`; it is used for the premises
  of a rule among which the copies of the cut formula are distributed.
-/

open List Formula Deriv

set_option linter.unusedSectionVars false

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/-! ## Lemmas on permutations -/

section PermLemmas

variable {α : Type} [DecidableEq α]

theorem perm_id_inv {X a : α} {Ψ : List α} {n : Nat} (h : [X].Perm (Ψ ++ replicate n a))
    (hn : n ≠ 0) : Ψ = [] ∧ X = a := by
  have hl := h.length_eq
  simp only [length_singleton, length_append, length_replicate] at hl
  have hΨ : Ψ = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hΨ
  have hn1 : n = 1 := by omega
  subst hn1
  exact ⟨rfl, by simpa using h⟩

theorem perm_head_principal {X a : α} {Γ Ψ : List α} {n : Nat}
    (h : (X :: Γ).Perm (Ψ ++ replicate n a)) (hX : X = a) (hn : n ≠ 0) :
    Γ.Perm (Ψ ++ replicate (n - 1) a) := by
  subst hX; perm_count [h]

theorem perm_head_other {X a : α} {Γ Ψ : List α} {n : Nat}
    (h : (X :: Γ).Perm (Ψ ++ replicate n a)) (hX : ¬ X = a) :
    X ∈ Ψ ∧ Γ.Perm (Ψ.erase X ++ replicate n a) := by
  have hmem : X ∈ Ψ := by
    have := h.subset (mem_cons_self ..)
    simp only [mem_append, mem_replicate] at this
    rcases this with h | ⟨_, h⟩
    · exact h
    · exact absurd h hX
  exact ⟨hmem, by perm_count [h, perm_cons_erase hmem]⟩

theorem mem_of_perm_rep {a : α} {Γ Ψ : List α} {n : Nat} (h : Γ.Perm (Ψ ++ replicate n a))
    (hn : n ≠ 0) : a ∈ Γ :=
  h.symm.subset (mem_append_right _ (mem_replicate.2 ⟨hn, rfl⟩))

/-- A splitting of the copies of `a` in `Γ₁ ++ Γ₂ ~ Ψ ++ aⁿ` among `Γ₁` and `Γ₂`. -/
structure Split (Γ₁ Γ₂ Ψ : List α) (a : α) (n : Nat) where
  i : Nat
  Ψa : List α
  Ψb : List α
  hi : i ≤ n
  hp₁ : Γ₁.Perm (Ψa ++ replicate i a)
  hp₂ : Γ₂.Perm (Ψb ++ replicate (n - i) a)
  hp₃ : (Ψa ++ Ψb).Perm Ψ

def split {Γ₁ Γ₂ Ψ : List α} {a : α} {n : Nat} (h : (Γ₁ ++ Γ₂).Perm (Ψ ++ replicate n a)) :
    Split Γ₁ Γ₂ Ψ a n where
  i := min (count a Γ₁) n
  Ψa := eraseN Γ₁ a (min (count a Γ₁) n)
  Ψb := eraseN Γ₂ a (n - min (count a Γ₁) n)
  hi := Nat.min_le_right _ _
  hp₁ := by perm_count
  hp₂ := by
    have := h.count_eq a
    simp only [count_append, count_replicate_self] at this
    perm_count [h]
  hp₃ := by
    have := h.count_eq a
    simp only [count_append, count_replicate_self] at this
    perm_count [h]

end PermLemmas

/-! ## Commuting a cut past a left rule whose principal formula is in `Ψ₂` -/

section Commute

variable {X 𝒞 : MFormula M} {Ψ₁ Ψ₂ : List (MFormula M)} [DecidableEq M]

def commute0 (hmem : X ∈ Ψ₂) (D : Deriv false (X :: (Ψ₁ ++ Ψ₂.erase X)) 𝒞) :
    Deriv false (Ψ₁ ++ Ψ₂) 𝒞 :=
  exch (by perm_count [perm_cons_erase hmem]) D

def commute1 (S : List (MFormula M)) (hmem : X ∈ Ψ₂)
    (rule : Deriv false (S ++ (Ψ₁ ++ Ψ₂.erase X)) 𝒞 → Deriv false (X :: (Ψ₁ ++ Ψ₂.erase X)) 𝒞)
    (D : Deriv false (Ψ₁ ++ (S ++ Ψ₂.erase X)) 𝒞) : Deriv false (Ψ₁ ++ Ψ₂) 𝒞 :=
  exch (by perm_count [perm_cons_erase hmem]) (rule (exch (by perm_count) D))

def commute2 (S T : List (MFormula M)) (hmem : X ∈ Ψ₂)
    (rule : Deriv false (S ++ (Ψ₁ ++ Ψ₂.erase X)) 𝒞 → Deriv false (T ++ (Ψ₁ ++ Ψ₂.erase X)) 𝒞 →
      Deriv false (X :: (Ψ₁ ++ Ψ₂.erase X)) 𝒞)
    (D : Deriv false (Ψ₁ ++ (S ++ Ψ₂.erase X)) 𝒞) (E : Deriv false (Ψ₁ ++ (T ++ Ψ₂.erase X)) 𝒞) :
    Deriv false (Ψ₁ ++ Ψ₂) 𝒞 :=
  exch (by perm_count [perm_cons_erase hmem]) (rule (exch (by perm_count) D) (exch (by perm_count) E))

end Commute

/-! ## Admissibility of multicut -/

/-- close goals about the declaration of independence -/
macro "doi" : tactic => `(tactic| (simp only [DoI_cons, DoI.append] at *; tauto))

theorem contr_of_mult {𝒜 : MFormula M} {Ψ : List (MFormula M)} {n : Nat} (hn : Mult 𝒜.1 n)
    (h₁ : Ψ ≥ₘ 𝒜.1) (h2 : 2 ≤ n) : ∀ x ∈ Ψ, 𝖢 ∈ σ x.1 :=
  fun x hx => sigma_mono (h₁ x hx) (hn.2 h2)

/-- termination: the lexicographic order on `(size 𝒜, size D, size E, phase)` -/
macro "decreasing_mcut" : tactic => `(tactic|
  (simp_wf
   try subst_vars
   simp only [Prod.lex_def, Deriv.size, RightD.size, RightD.size_toDeriv, Formula.size,
     true_and, lt_self_iff_false, false_or, or_false, false_and]
   omega))

variable [DecidableEq M]

set_option maxHeartbeats 2000000 in
mutual

/-- **Admissibility of multicut** (Theorem 1), by analysis of the last rule of `D`. -/
def mcut {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ₂ Δ : List (MFormula M)} (n : Nat)
    (hn : Mult 𝒜.1 n) (h₁ : Ψ₁ ≥ₘ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (D : Deriv false Ψ₁ 𝒜) (E : Deriv false Δ 𝒞) (hΔ : Δ.Perm (Ψ₂ ++ replicate n 𝒜)) :
    Deriv false (Ψ₁ ++ Ψ₂) 𝒞 :=
  if hn0 : n = 0 then
    -- cut out zero copies: weaken `Ψ₁` (every mode in `Ψ₁` admits weakening)
    weakenAll Ψ₁ (fun x hx => sigma_mono (h₁ x hx) (hn.1 hn0))
      (exch (by subst hn0; simpa using hΔ) E)
  else
  match D with
  -- identity case
  | .id _ => contractRep n hn0 hn.2 (exch (by perm_count [hΔ]) E)
  | .cut hc _ _ _ _ => nomatch hc
  -- commuting cases for `D`
  | .exch hp D₁ => exch (hp.append_right Ψ₂) (mcut n hn (DoI.of_perm hp h₁) hk D₁ E hΔ)
  | .weaken hw D₁ => weaken hw (mcut n hn (DoI_cons.1 h₁).2 hk D₁ E hΔ)
  | .contract hc D₁ => contract hc (mcut n hn (by doi) hk D₁ E hΔ)
  | .impL (inst := inst) hΓ D₁ D₂ =>
    exch (by simp) (impL (inst := inst) hΓ D₁ (mcut n hn (by doi) hk D₂ E hΔ))
  | .tensorL D₁ => tensorL (mcut n hn (by doi) hk D₁ E hΔ)
  | .oneL D₁ => oneL (mcut n hn (by doi) hk D₁ E hΔ)
  | .plusL D₁ D₂ => plusL (mcut n hn (by doi) hk D₁ E hΔ) (mcut n hn (by doi) hk D₂ E hΔ)
  | .zeroL => zeroL
  | .withL₁ D₁ => withL₁ (mcut n hn (by doi) hk D₁ E hΔ)
  | .withL₂ D₁ => withL₂ (mcut n hn (by doi) hk D₁ E hΔ)
  | .upL hk' D₁ => upL (le_trans hk hk') (mcut n hn (by doi) hk D₁ E hΔ)
  | .downL (h := hml) D₁ =>
    downL (mcut n hn (by simp only [DoI_cons] at h₁ ⊢; exact ⟨le_trans h₁.1 hml, h₁.2⟩) hk D₁ E hΔ)
  -- `D` ends in a right rule: analyse `E`
  | .impR D₁ => mcutE n hn0 hn h₁ hk (.impR D₁) _ (le_refl _) E hΔ
  | .tensorR D₁ D₂ => mcutE n hn0 hn h₁ hk (.tensorR D₁ D₂) _ (le_refl _) E hΔ
  | .oneR => mcutE n hn0 hn h₁ hk .oneR _ (le_refl _) E hΔ
  | .plusR₁ D₁ => mcutE n hn0 hn h₁ hk (.plusR₁ D₁) _ (le_refl _) E hΔ
  | .plusR₂ D₁ => mcutE n hn0 hn h₁ hk (.plusR₂ D₁) _ (le_refl _) E hΔ
  | .withR D₁ D₂ => mcutE n hn0 hn h₁ hk (.withR D₁ D₂) _ (le_refl _) E hΔ
  | .topR => mcutE n hn0 hn h₁ hk .topR _ (le_refl _) E hΔ
  | .upR h D₁ => mcutE n hn0 hn h₁ hk (.upR h D₁) _ (le_refl _) E hΔ
  | .downR h hΓ D₁ => mcutE n hn0 hn h₁ hk (.downR h hΓ D₁) _ (le_refl _) E hΔ
termination_by (𝒜.2.size, D.size, E.size, 2)
decreasing_by all_goals decreasing_mcut

/-- Multicut where `D` ends in a right rule, by analysis of the last rule of `E`. -/
def mcutE {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ₂ Δ : List (MFormula M)} (n : Nat) (hn0 : n ≠ 0)
    (hn : Mult 𝒜.1 n) (h₁ : Ψ₁ ≥ₘ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (R : RightD Ψ₁ 𝒜) (sz : Nat) (hsz : R.size ≤ sz)
    (E : Deriv false Δ 𝒞) (hΔ : Δ.Perm (Ψ₂ ++ replicate n 𝒜)) :
    Deriv false (Ψ₁ ++ Ψ₂) 𝒞 :=
  match E with
  -- identity case
  | .id _ => by
    obtain ⟨rfl, rfl⟩ := perm_id_inv hΔ hn0
    exact exch (by simp) R.toDeriv
  | .cut hc _ _ _ _ => nomatch hc
  -- exchange
  | .exch hp E₁ => mcutE n hn0 hn h₁ hk R sz hsz E₁ (hp.trans hΔ)
  -- weakening: principal structural case, or commuting case
  | .weaken (𝒜 := X) hw E₁ =>
    if hX : X = 𝒜 then
      have hp := perm_head_principal hΔ hX hn0
      if hn1 : n - 1 = 0 then
        weakenAll Ψ₁ (fun x hx => sigma_mono (h₁ x hx) (by rw [← hX]; exact hw))
          (exch (by perm_count [hp]) E₁)
      else
        mcutE (n - 1) hn1 ⟨fun h => absurd h hn1, fun h => hn.2 (by omega)⟩ h₁ hk R sz hsz E₁ hp
    else
      have hp := perm_head_other hΔ hX
      commute1 [] hp.1 (fun d => weaken hw d) (mcutE n hn0 hn h₁ hk R sz hsz E₁ hp.2)
  -- contraction: principal structural case, or commuting case
  | .contract (𝒜 := X) hc E₁ =>
    if hX : X = 𝒜 then
      mcutE (n + 1) (by omega) ⟨fun h => absurd h (by omega), fun _ => by rw [← hX]; exact hc⟩
        h₁ hk R sz hsz E₁ (by subst hX; perm_count [hΔ])
    else
      have hp := perm_head_other hΔ hX
      commute1 [X, X] hp.1 (fun d => contract hc d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
  -- right rules of `E`: commuting cases
  | .impR (m := m') (A := X) (B := Y) E₁ =>
    impR (exch (by perm_count) (mcutE n hn0 hn h₁ hk R sz hsz E₁ (Ψ₂ := ⟨m', X⟩ :: Ψ₂) (by perm_count [hΔ])) :
      Deriv false (⟨m', X⟩ :: (Ψ₁ ++ Ψ₂)) ⟨m', Y⟩)
  | .tensorR (Γ₁ := Γ₁) (Γ₂ := Γ₂) E₁ E₂ =>
    let s := split hΔ
    exch (by perm_count [s.hp₃])
      (absorb₂ s.i (n - s.i) (by have := s.hi; omega)
        (fun h₁' h₂' => contr_of_mult hn h₁ (by omega))
        (exch (Δ := optL s.i Ψ₁ ++ optL (n - s.i) Ψ₁ ++ (s.Ψa ++ s.Ψb)) (by perm_count)
          (tensorR
            (mcutOpt s.i (fun h => hn.2 (by have := s.hi; omega)) h₁ (fun _ => hk) R sz hsz E₁ s.hp₁)
            (mcutOpt (n - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₂ s.hp₂))))
  | .oneR => absurd hΔ.length_eq (by simp; omega)
  | .plusR₁ E₁ => plusR₁ (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ)
  | .plusR₂ E₁ => plusR₂ (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ)
  | .withR E₁ E₂ => withR (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ) (mcutE n hn0 hn h₁ hk R sz hsz E₂ hΔ)
  | .topR => topR
  | .upR h E₁ => upR h (mcutE n hn0 hn h₁ (le_trans h hk) R sz hsz E₁ hΔ)
  | .downR h hΓ E₁ =>
    have hl := hΓ _ (mem_of_perm_rep hΔ hn0)
    downR h (DoI.append.2 ⟨DoI.mono hl h₁, fun x hx => hΓ x (hΔ.symm.subset (mem_append_left _ hx))⟩)
      (mcutE n hn0 hn h₁ hl R sz hsz E₁ hΔ)
  -- left rules of `E`: principal cases, or commuting cases
  | .impL (m := m') (inst := inst) (A := X) (B := Y) (Γ₁ := Γ₁) (Γ₂ := Γ₂) hΓ E₁ E₂ =>
    if hP : (⟨m', .Imp (imp := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      let s := split hp
      have hi := s.hi
      have hp₁ := s.hp₁
      have hp₃ := s.hp₃
      have E₁' := mcutOpt s.i (fun h => hn.2 (by omega)) h₁ (fun _ => le_refl m') R sz hsz E₁ s.hp₁
      have E₂' := mcutOpt (n - 1 - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₂
        (Ψ' := ⟨m', Y⟩ :: s.Ψb) (by perm_count [s.hp₂])
      cases R with
      | impR D₁ =>
        have hF : optL s.i Ψ₁ ++ s.Ψa ≥ₘ m' :=
          DoI.append.2 ⟨DoI.optL (fun _ => h₁), DoI.of_perm_left s.hp₁ hΓ⟩
        let F := mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) hF (le_refl m') E₁' D₁ (Ψ₂ := Ψ₁) (by perm_count)
        let G := mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) (DoI.append.2 ⟨hF, h₁⟩) hk F E₂'
          (Ψ₂ := optL (n - 1 - s.i) Ψ₁ ++ s.Ψb) (by perm_count)
        exact exch (by perm_count [hp₃])
          (absorb (n - 1 - s.i) (fun h => contr_of_mult hn h₁ (by omega))
            (exch (Δ := optL (n - 1 - s.i) Ψ₁ ++ Ψ₁ ++ (s.Ψa ++ s.Ψb)) (by perm_count)
              (absorb s.i (fun h => contr_of_mult hn h₁ (by omega))
                (exch (Δ := optL s.i Ψ₁ ++ Ψ₁ ++ (optL (n - 1 - s.i) Ψ₁ ++ (s.Ψa ++ s.Ψb)))
                  (by perm_count) G))))
    else
      have hp := perm_head_other hΔ hP
      let s := split hp.2
      have hmem := hp.1
      have hp₃ := s.hp₃
      have hk₁ : s.i ≠ 0 → m' ≤ 𝒜.1 := fun h => hΓ _ (mem_of_perm_rep s.hp₁ h)
      exch (by perm_count [hp₃, perm_cons_erase hmem])
        (absorb₂ s.i (n - s.i) (by have := s.hi; omega)
          (fun h₁' h₂' => contr_of_mult hn h₁ (by omega))
          (exch (Δ := optL s.i Ψ₁ ++ optL (n - s.i) Ψ₁ ++
              ((⟨m', .Imp (imp := inst) X Y⟩ : MFormula M) :: (s.Ψa ++ s.Ψb))) (by perm_count)
            (impL (DoI.append.2 ⟨DoI.optL (fun h => DoI.mono (hk₁ h) h₁), DoI.of_perm_left s.hp₁ hΓ⟩)
              (mcutOpt s.i (fun h => hn.2 (by have := s.hi; omega)) h₁ hk₁ R sz hsz E₁ s.hp₁)
              (exch (Δ := ⟨m', Y⟩ :: (optL (n - s.i) Ψ₁ ++ s.Ψb)) (by perm_count)
                (mcutOpt (n - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₂
                  (Ψ' := ⟨m', Y⟩ :: s.Ψb) (by perm_count [s.hp₂]))))))
  | .tensorL (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .Tensor (tensor := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ :: ⟨m', Y⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | @tensorR Γa Γb _ _ _ _ D₁ D₂ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) (DoI.append.1 h₁).2 hk D₂
            (mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) (DoI.append.1 h₁).1 hk D₁ E₁'
              (Ψ₂ := optL (n - 1) (Γa ++ Γb) ++ ⟨m', Y⟩ :: Ψ₂) (by perm_count))
            (Ψ₂ := Γa ++ (optL (n - 1) (Γa ++ Γb) ++ Ψ₂)) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute1 [⟨m', X⟩, ⟨m', Y⟩] hp.1 (fun d => tensorL d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
  | .oneL (m := m') (inst := inst) E₁ =>
    if hP : (⟨m', .One (one := inst)⟩ : MFormula M) = 𝒜 then by
      subst hP
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁ (Ψ' := Ψ₂)
        (perm_head_principal hΔ rfl hn0)
      cases R with
      | oneR => exact exch (by simp) E₁'
    else
      have hp := perm_head_other hΔ hP
      commute1 [] hp.1 (fun d => oneL d) (mcutE n hn0 hn h₁ hk R sz hsz E₁ hp.2)
  | .plusL (m := m') (inst := inst) (A := X) (B := Y) E₁ E₂ =>
    if hP : (⟨m', .Plus (plus := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ :: Ψ₂) (by perm_count [hp])
      have E₂' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₂
        (Ψ' := ⟨m', Y⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | plusR₁ D₁ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) h₁ hk D₁
            (E₁' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨m', X⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
      | plusR₂ D₁ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) h₁ hk D₁
            (E₂' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨m', Y⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute2 [⟨m', X⟩] [⟨m', Y⟩] hp.1 (fun d e => plusL d e)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
        (mcutE n hn0 hn h₁ hk R sz hsz E₂ (by perm_count [hp.2]))
  | .zeroL (m := m') (inst := inst) =>
    if hP : (⟨m', .Zero (zero := inst)⟩ : MFormula M) = 𝒜 then by
      subst hP
      cases R
    else
      commute0 (perm_head_other hΔ hP).1 zeroL
  | .withL₁ (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .With (with_ := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | withR D₁ D₂ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) h₁ hk D₁
            (E₁' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨m', X⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute1 [⟨m', X⟩] hp.1 (fun d => withL₁ d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
  | .withL₂ (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .With (with_ := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨m', Y⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | withR D₁ D₂ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) h₁ hk D₂
            (E₁' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨m', Y⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute1 [⟨m', Y⟩] hp.1 (fun d => withL₂ d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
  | .upL (k := k') (m := m') (inst := inst) (h := hkm) (A := X) hkk E₁ =>
    if hP : (⟨m', .Up (up := inst) hkm X⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨k', X⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | upR _ D₁ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨k', X⟩) 1 (Mult.one _) (DoI.mono hkm h₁) hkk D₁
            (E₁' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨k', X⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute1 [⟨k', X⟩] hp.1 (fun d => upL hkk d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
  | .downL (m := m') (l := l) (inst := inst) (h := hml) (A := X) E₁ =>
    if hP : (⟨m', .Down (down := inst) hml X⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := perm_head_principal hΔ rfl hn0
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => hk) R sz hsz E₁
        (Ψ' := ⟨l, X⟩ :: Ψ₂) (by perm_count [hp])
      cases R with
      | downR _ hΨ D₁ =>
        exact absorb (n - 1) (fun h => contr_of_mult hn h₁ (by omega)) (exch (by perm_count)
          (mcut (𝒜 := ⟨l, X⟩) 1 (Mult.one _) hΨ (le_trans hk hml) D₁
            (E₁' : Deriv false (optL (n - 1) Ψ₁ ++ ⟨l, X⟩ :: Ψ₂) _)
            (Ψ₂ := optL (n - 1) Ψ₁ ++ Ψ₂) (by perm_count)))
    else
      have hp := perm_head_other hΔ hP
      commute1 [⟨l, X⟩] hp.1 (fun d => downL d)
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by perm_count [hp.2]))
termination_by (𝒜.2.size, sz, E.size, 0)
decreasing_by all_goals decreasing_mcut

/-- Multicut of `c` copies, where `c = 0` means no cut at all. -/
def mcutOpt {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ' Γ : List (MFormula M)} (c : Nat)
    (hc : 2 ≤ c → 𝖢 ∈ σ 𝒜.1) (h₁ : Ψ₁ ≥ₘ 𝒜.1) (hk : c ≠ 0 → 𝒞.1 ≤ 𝒜.1)
    (R : RightD Ψ₁ 𝒜) (sz : Nat) (hsz : R.size ≤ sz)
    (E : Deriv false Γ 𝒞) (h : Γ.Perm (Ψ' ++ replicate c 𝒜)) :
    Deriv false (optL c Ψ₁ ++ Ψ') 𝒞 :=
  match c, hc, hk, h with
  | 0, _, _, h => exch (by simpa using h) E
  | c + 1, hc, hk, h =>
    mcutE (c + 1) (by omega) ⟨fun h => absurd h (by omega), hc⟩ h₁ (hk (by omega)) R sz hsz E h
termination_by (𝒜.2.size, sz, E.size, 1)
decreasing_by all_goals decreasing_mcut

end

/-- **Cut elimination** (Theorem 2): every derivation can be turned into a cut-free one. -/
def cutElim {Γ : List (MFormula M)} {𝒞 : MFormula M} : Deriv true Γ 𝒞 → Deriv false Γ 𝒞
  | .id 𝒜 => .id 𝒜
  | .cut (Γ₂ := Γ₂) (𝒜 := 𝒜) _ h₁ hk D E =>
    mcut 1 (Mult.one _) h₁ hk (cutElim D) (cutElim E) (Ψ₂ := Γ₂) (perm_append_singleton 𝒜 Γ₂).symm
  | .weaken h D => .weaken h (cutElim D)
  | .contract h D => .contract h (cutElim D)
  | .exch h D => .exch h (cutElim D)
  | .impR D => .impR (cutElim D)
  | .impL h D E => .impL h (cutElim D) (cutElim E)
  | .tensorR D E => .tensorR (cutElim D) (cutElim E)
  | .tensorL D => .tensorL (cutElim D)
  | .oneR => .oneR
  | .oneL D => .oneL (cutElim D)
  | .plusR₁ D => .plusR₁ (cutElim D)
  | .plusR₂ D => .plusR₂ (cutElim D)
  | .plusL D E => .plusL (cutElim D) (cutElim E)
  | .zeroL => .zeroL
  | .withR D E => .withR (cutElim D) (cutElim E)
  | .withL₁ D => .withL₁ (cutElim D)
  | .withL₂ D => .withL₂ (cutElim D)
  | .topR => .topR
  | .upR h D => .upR h (cutElim D)
  | .upL h D => .upL h (cutElim D)
  | .downR h hΓ D => .downR h hΓ (cutElim D)
  | .downL D => .downL (cutElim D)

/-- The cut rule is admissible in the cut-free system. -/
def cutAdmissible {Γ₁ Γ₂ : List (MFormula M)} {𝒜 𝒞 : MFormula M}
    (h₁ : Γ₁ ≥ₘ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (D : Deriv false Γ₁ 𝒜) (E : Deriv false (𝒜 :: Γ₂) 𝒞) : Deriv false (Γ₁ ++ Γ₂) 𝒞 :=
  mcut 1 (Mult.one _) h₁ hk D E (perm_append_singleton 𝒜 Γ₂).symm

/-- Cut elimination, as a statement about provability. -/
theorem cut_elimination {Γ : List (MFormula M)} {𝒞 : MFormula M} :
    Nonempty (Deriv true Γ 𝒞) ↔ Nonempty (Deriv false Γ 𝒞) :=
  ⟨fun ⟨D⟩ => ⟨cutElim D⟩, fun ⟨D⟩ => ⟨D.toCut⟩⟩
