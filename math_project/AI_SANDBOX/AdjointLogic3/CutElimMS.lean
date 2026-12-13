import AI_SANDBOX.AdjointLogic3.SequentMS

/-!
# Cut elimination for ADJᴱ with multiset contexts

The multiset version of `AdjointIkadai.CutElim` (Section 2.1.1 of the thesis excerpt).

* `MS.mcut` is the admissibility of multicut (Theorem 1);
* `MS.cutElim` is cut elimination (Theorem 2).

Both are computable functions on derivations. The context of the second premise of a
multicut is any `Δ` with `Δ = Ψ₂ + 𝒜ⁿ` (an equality of multisets). As in the list
version, the recursion is split into `mcut` (analysis of `D`), `mcutE` (analysis of
`E`, when `D` ends in a right rule) and `mcutOpt` (cut `c ≥ 0` copies), with the
well-founded measure `(size 𝒜, size D, size E)`.

Whenever a whole context `Ψ₁` has to be weakened or contracted, its elements are
enumerated through the list `D.ctx` computed from the derivation `D`.
-/

open Formula

set_option linter.unusedSectionVars false

namespace MS

open MS.Deriv

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/-! ## Lemmas on multisets -/

section MultisetLemmas

variable {α : Type} [DecidableEq α]

theorem id_inv {X a : α} {Ψ : Multiset α} {n : Nat}
    (h : ({X} : Multiset α) = Ψ + Multiset.replicate n a) (hn : n ≠ 0) : Ψ = 0 ∧ X = a := by
  have hc := congrArg Multiset.card h
  simp only [Multiset.card_singleton, Multiset.card_add, Multiset.card_replicate] at hc
  have hΨ : Ψ = 0 := Multiset.card_eq_zero.1 (by omega)
  subst hΨ
  have hn1 : n = 1 := by omega
  subst hn1
  exact ⟨rfl, by simpa using h⟩

theorem head_principal {X a : α} {Γ Ψ : Multiset α} {n : Nat}
    (h : X ::ₘ Γ = Ψ + Multiset.replicate n a) (hX : X = a) (hn : n ≠ 0) :
    Γ = Ψ + Multiset.replicate (n - 1) a := by
  subst hX; ms_count [h]

theorem eq_cons_sub {X : α} {Ψ : Multiset α} (h : X ∈ Ψ) : Ψ = X ::ₘ (Ψ - {X}) := by
  ms_count [Multiset.count_pos.2 h]

theorem head_other {X a : α} {Γ Ψ : Multiset α} {n : Nat}
    (h : X ::ₘ Γ = Ψ + Multiset.replicate n a) (hX : ¬ X = a) :
    X ∈ Ψ ∧ Γ = (Ψ - {X}) + Multiset.replicate n a := by
  have hmem : X ∈ Ψ := by
    have := h ▸ Multiset.mem_cons_self X Γ
    simp only [Multiset.mem_add, Multiset.mem_replicate] at this
    rcases this with h | ⟨_, h⟩
    · exact h
    · exact absurd h hX
  exact ⟨hmem, by ms_count [h, eq_cons_sub hmem]⟩

theorem mem_of_rep {a : α} {Γ Ψ : Multiset α} {n : Nat}
    (h : Γ = Ψ + Multiset.replicate n a) (hn : n ≠ 0) : a ∈ Γ :=
  h ▸ Multiset.mem_add.2 (.inr (Multiset.mem_replicate.2 ⟨hn, rfl⟩))

theorem eraseN_spec {l : List α} {Ψ : Multiset α} {a : α} {n : Nat}
    (h : (l : Multiset α) = Ψ + Multiset.replicate n a) :
    ((eraseN l a n : List α) : Multiset α) = Ψ := by
  ms_count [h]

/-- A splitting of the copies of `a` in `Γ₁ + Γ₂ = Ψ + aⁿ` among `Γ₁` and `Γ₂`. -/
structure Split (Γ₁ Γ₂ Ψ : Multiset α) (a : α) (n : Nat) where
  i : Nat
  Ψa : Multiset α
  Ψb : Multiset α
  hi : i ≤ n
  hp₁ : Γ₁ = Ψa + Multiset.replicate i a
  hp₂ : Γ₂ = Ψb + Multiset.replicate (n - i) a
  hp₃ : Ψa + Ψb = Ψ

def split {Γ₁ Γ₂ Ψ : Multiset α} {a : α} {n : Nat}
    (h : Γ₁ + Γ₂ = Ψ + Multiset.replicate n a) : Split Γ₁ Γ₂ Ψ a n where
  i := min (Γ₁.count a) n
  Ψa := Γ₁ - Multiset.replicate (min (Γ₁.count a) n) a
  Ψb := Γ₂ - Multiset.replicate (n - min (Γ₁.count a) n) a
  hi := Nat.min_le_right _ _
  hp₁ := by ms_count
  hp₂ := by
    have := congrArg (Multiset.count a) h
    simp only [Multiset.count_add, Multiset.count_replicate_self] at this
    ms_count [h]
  hp₃ := by
    have := congrArg (Multiset.count a) h
    simp only [Multiset.count_add, Multiset.count_replicate_self] at this
    ms_count [h]

end MultisetLemmas

variable [DecidableEq M]

theorem mem_ctx {c : Bool} {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (D : Deriv c Γ 𝒞)
    {x : MFormula M} (hx : x ∈ D.ctx) : x ∈ Γ :=
  D.ctx_spec ▸ Multiset.mem_coe.2 hx

theorem contr_of_mult {𝒜 : MFormula M} {Ψ : Multiset (MFormula M)} {n : Nat}
    (hn : Mult 𝒜.1 n) (h₁ : Ψ ≥ₘₛ 𝒜.1) (h2 : 2 ≤ n) : ∀ x ∈ Ψ, 𝖢 ∈ σ x.1 :=
  fun x hx => sigma_mono (h₁ x hx) (hn.2 h2)

/-! ## Commuting a cut past a left rule whose principal formula is in `Ψ₂` -/

section Commute

variable {X 𝒞 : MFormula M} {Ψ₁ Ψ₂ : Multiset (MFormula M)}

def commute1 (S : Multiset (MFormula M)) (hmem : X ∈ Ψ₂)
    (rule : Deriv false (S + (Ψ₁ + (Ψ₂ - {X}))) 𝒞 → Deriv false (X ::ₘ (Ψ₁ + (Ψ₂ - {X}))) 𝒞)
    (D : Deriv false (Ψ₁ + (S + (Ψ₂ - {X}))) 𝒞) : Deriv false (Ψ₁ + Ψ₂) 𝒞 :=
  (rule (D.cast (by ms_count))).cast (by ms_count [eq_cons_sub hmem])

def commute2 (S T : Multiset (MFormula M)) (hmem : X ∈ Ψ₂)
    (rule : Deriv false (S + (Ψ₁ + (Ψ₂ - {X}))) 𝒞 → Deriv false (T + (Ψ₁ + (Ψ₂ - {X}))) 𝒞 →
      Deriv false (X ::ₘ (Ψ₁ + (Ψ₂ - {X}))) 𝒞)
    (D : Deriv false (Ψ₁ + (S + (Ψ₂ - {X}))) 𝒞) (E : Deriv false (Ψ₁ + (T + (Ψ₂ - {X}))) 𝒞) :
    Deriv false (Ψ₁ + Ψ₂) 𝒞 :=
  (rule (D.cast (by ms_count)) (E.cast (by ms_count))).cast (by ms_count [eq_cons_sub hmem])

end Commute

/-! ## Admissibility of multicut -/

/-- close goals about the declaration of independence -/
macro "doi_ms" : tactic => `(tactic| (simp only [DoI_cons, DoI_add] at *; tauto))

/-- termination: the lexicographic order on `(size 𝒜, size D, size E, phase)` -/
macro "decreasing_mcut_ms" : tactic => `(tactic|
  (simp_wf
   try subst_vars
   simp only [Prod.lex_def, Deriv.size, RightD.size, Formula.size,
     true_and, lt_self_iff_false, false_or, or_false, false_and]
   omega))

set_option maxHeartbeats 2000000 in
mutual

/-- **Admissibility of multicut** (Theorem 1), by analysis of the last rule of `D`. -/
def mcut {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ₂ Δ : Multiset (MFormula M)} (n : Nat)
    (hn : Mult 𝒜.1 n) (h₁ : Ψ₁ ≥ₘₛ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (D : Deriv false Ψ₁ 𝒜) (E : Deriv false Δ 𝒞) (hΔ : Δ = Ψ₂ + Multiset.replicate n 𝒜) :
    Deriv false (Ψ₁ + Ψ₂) 𝒞 :=
  if hn0 : n = 0 then
    -- cut out zero copies: weaken `Ψ₁` (every mode in `Ψ₁` admits weakening)
    (weakenAll D.ctx (fun x hx => sigma_mono (h₁ x (mem_ctx D hx)) (hn.1 hn0))
      (E.cast (by subst hn0; simpa using hΔ))).cast (by rw [D.ctx_spec])
  else
  match D with
  -- identity case
  | .id _ => (contractRep (Γ := Ψ₂) n hn0 hn.2 (E.cast (by ms_count [hΔ]))).cast (by ms_count)
  | .cut hc _ _ _ _ => nomatch hc
  -- commuting cases for `D`
  | .weaken hw D₁ => (weaken hw (mcut n hn (DoI_cons.1 h₁).2 hk D₁ E hΔ)).cast (by ms_count)
  | .contract (Γ := Γ') (𝒜 := X) hc D₁ =>
    (contract (𝒜 := X) (Γ := Γ' + Ψ₂) hc
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .impL (m := m') (inst := inst) (A := X) (B := Y) (Γ₂ := Γ₂) hΓ D₁ D₂ =>
    (impL (m := m') (inst := inst) (A := X) (B := Y) (Γ₂ := Γ₂ + Ψ₂) hΓ D₁
      ((mcut n hn (by doi_ms) hk D₂ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .tensorL (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ') D₁ =>
    (tensorL (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ' + Ψ₂)
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .oneL (m := m') (inst := inst) (Γ := Γ') D₁ =>
    (oneL (m := m') (inst := inst) (Γ := Γ' + Ψ₂)
      (mcut n hn (by doi_ms) hk D₁ E hΔ)).cast (by ms_count)
  | .plusL (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ') D₁ D₂ =>
    (plusL (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ' + Ψ₂)
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))
      ((mcut n hn (by doi_ms) hk D₂ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .zeroL (inst := inst) l =>
    (zeroL (inst := inst) (l ++ eraseN E.ctx 𝒜 n)).cast (by ms_count [E.ctx_spec, hΔ])
  | .withL₁ (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ') D₁ =>
    (withL₁ (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ' + Ψ₂)
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .withL₂ (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ') D₁ =>
    (withL₂ (m := m') (inst := inst) (A := X) (B := Y) (Γ := Γ' + Ψ₂)
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .upL (k := k') (m := m') (inst := inst) (h := hkm) (A := X) (Γ := Γ') hk' D₁ =>
    (upL (k := k') (m := m') (inst := inst) (h := hkm) (A := X) (Γ := Γ' + Ψ₂) (le_trans hk hk')
      ((mcut n hn (by doi_ms) hk D₁ E hΔ).cast (by ms_count))).cast (by ms_count)
  | .downL (m := m') (l := l) (inst := inst) (h := hml) (A := X) (Γ := Γ') D₁ =>
    (downL (m := m') (l := l) (inst := inst) (h := hml) (A := X) (Γ := Γ' + Ψ₂)
      ((mcut n hn (by simp only [DoI_cons] at h₁ ⊢; exact ⟨le_trans h₁.1 hml, h₁.2⟩) hk D₁ E hΔ).cast
        (by ms_count))).cast (by ms_count)
  -- `D` ends in a right rule: analyse `E`
  | .impR D₁ => mcutE n hn0 hn h₁ hk (.impR D₁) _ (le_refl _) E hΔ
  | .tensorR D₁ D₂ => mcutE n hn0 hn h₁ hk (.tensorR D₁ D₂) _ (le_refl _) E hΔ
  | .oneR => mcutE n hn0 hn h₁ hk .oneR _ (le_refl _) E hΔ
  | .plusR₁ D₁ => mcutE n hn0 hn h₁ hk (.plusR₁ D₁) _ (le_refl _) E hΔ
  | .plusR₂ D₁ => mcutE n hn0 hn h₁ hk (.plusR₂ D₁) _ (le_refl _) E hΔ
  | .withR D₁ D₂ => mcutE n hn0 hn h₁ hk (.withR D₁ D₂) _ (le_refl _) E hΔ
  | .topR l => mcutE n hn0 hn h₁ hk (.topR l) _ (le_refl _) E hΔ
  | .upR h D₁ => mcutE n hn0 hn h₁ hk (.upR h D₁) _ (le_refl _) E hΔ
  | .downR h hΓ D₁ => mcutE n hn0 hn h₁ hk (.downR h hΓ D₁) _ (le_refl _) E hΔ
termination_by (𝒜.2.size, D.size, E.size, 2)
decreasing_by all_goals decreasing_mcut_ms

/-- Multicut where `D` ends in a right rule, by analysis of the last rule of `E`. -/
def mcutE {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ₂ Δ : Multiset (MFormula M)} (n : Nat) (hn0 : n ≠ 0)
    (hn : Mult 𝒜.1 n) (h₁ : Ψ₁ ≥ₘₛ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (R : RightD Ψ₁ 𝒜) (sz : Nat) (hsz : R.size ≤ sz)
    (E : Deriv false Δ 𝒞) (hΔ : Δ = Ψ₂ + Multiset.replicate n 𝒜) :
    Deriv false (Ψ₁ + Ψ₂) 𝒞 :=
  match E with
  -- identity case
  | .id _ => by
    obtain ⟨rfl, rfl⟩ := id_inv hΔ hn0
    exact R.toDeriv.cast (by simp)
  | .cut hc _ _ _ _ => nomatch hc
  -- weakening: principal structural case, or commuting case
  | .weaken (𝒜 := X) hw E₁ =>
    if hX : X = 𝒜 then
      have hp := head_principal hΔ hX hn0
      if hn1 : n - 1 = 0 then
        (weakenAll R.toDeriv.ctx
          (fun x hx => sigma_mono (h₁ x (mem_ctx R.toDeriv hx)) (by rw [← hX]; exact hw))
          (E₁.cast (Δ := Ψ₂) (by ms_count [hp]))).cast (by rw [R.toDeriv.ctx_spec])
      else
        mcutE (n - 1) hn1 ⟨fun h => absurd h hn1, fun h => hn.2 (by omega)⟩ h₁ hk R sz hsz E₁ hp
    else
      have hp := head_other hΔ hX
      commute1 0 hp.1 (fun d => weaken hw (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  -- contraction: principal structural case, or commuting case
  | .contract (𝒜 := X) hc E₁ =>
    if hX : X = 𝒜 then
      mcutE (n + 1) (by omega) ⟨fun h => absurd h (by omega), fun _ => by rw [← hX]; exact hc⟩
        h₁ hk R sz hsz E₁ (by subst hX; ms_count [hΔ])
    else
      have hp := head_other hΔ hX
      commute1 (X ::ₘ X ::ₘ 0) hp.1 (fun d => contract hc (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  -- right rules of `E`: commuting cases
  | .impR (m := m') (A := X) (B := Y) (Γ := Δ') E₁ =>
    impR ((mcutE (Δ := ⟨m', X⟩ ::ₘ Δ') (𝒞 := ⟨m', Y⟩) n hn0 hn h₁ hk R sz hsz E₁ (Ψ₂ := ⟨m', X⟩ ::ₘ Ψ₂) (by ms_count [hΔ])).cast
      (by ms_count) : Deriv false (⟨m', X⟩ ::ₘ (Ψ₁ + Ψ₂)) ⟨m', Y⟩)
  | .tensorR (Γ₁ := Γ₁) (Γ₂ := Γ₂) E₁ E₂ =>
    let s := split hΔ
    (absorb₂ R.toDeriv.ctx R.toDeriv.ctx_spec s.i (n - s.i) (by have := s.hi; omega)
      (fun h₁' h₂' => contr_of_mult hn h₁ (by omega))
      ((tensorR
          (mcutOpt s.i (fun h => hn.2 (by have := s.hi; omega)) h₁ (fun _ => by exact hk) R sz hsz E₁ s.hp₁)
          (mcutOpt (n - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₂ s.hp₂)).cast
        (Δ := optM s.i Ψ₁ + optM (n - s.i) Ψ₁ + (s.Ψa + s.Ψb)) (by ms_count))).cast
      (by ms_count [s.hp₃])
  | .oneR => absurd (congrArg Multiset.card hΔ) (by simp; omega)
  | .plusR₁ E₁ => plusR₁ (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ)
  | .plusR₂ E₁ => plusR₂ (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ)
  | .withR E₁ E₂ =>
    withR (mcutE n hn0 hn h₁ hk R sz hsz E₁ hΔ) (mcutE n hn0 hn h₁ hk R sz hsz E₂ hΔ)
  | .topR (inst := inst) l =>
    (topR (inst := inst) (R.toDeriv.ctx ++ eraseN l 𝒜 n)).cast
      (by ms_count [R.toDeriv.ctx_spec, hΔ])
  | .upR h E₁ => upR h (mcutE n hn0 hn h₁ (le_trans h hk) R sz hsz E₁ hΔ)
  | .downR h hΓ E₁ =>
    have hl := hΓ _ (mem_of_rep hΔ hn0)
    downR h (DoI_add.2 ⟨DoI.mono hl h₁,
        fun x hx => hΓ x (hΔ ▸ Multiset.mem_add.2 (.inl hx))⟩)
      (mcutE n hn0 hn h₁ hl R sz hsz E₁ hΔ)
  -- left rules of `E`: principal cases, or commuting cases
  | .impL (m := m') (inst := inst) (A := X) (B := Y) (Γ₁ := Γ₁) (Γ₂ := Γ₂) hΓ E₁ E₂ =>
    if hP : (⟨m', .Imp (imp := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      let s := split hp
      have hi := s.hi
      have hp₃ := s.hp₃
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt s.i (fun h => hn.2 (by omega)) h₁ (fun _ => le_refl m') R sz hsz E₁ s.hp₁
      have E₂' := mcutOpt (n - 1 - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₂
        (Ψ' := ⟨m', Y⟩ ::ₘ s.Ψb) (by ms_count [s.hp₂])
      cases R with
      | impR D₁ =>
        have hF : optM s.i Ψ₁ + s.Ψa ≥ₘₛ m' :=
          DoI_add.2 ⟨DoI.optM (fun _ => h₁), DoI.of_eq_add s.hp₁ hΓ⟩
        let F := mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) hF (le_refl m') E₁' D₁ (Ψ₂ := Ψ₁)
          (by ms_count)
        let G := mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) (DoI_add.2 ⟨hF, h₁⟩) hk F E₂'
          (Ψ₂ := optM (n - 1 - s.i) Ψ₁ + s.Ψb) (by ms_count)
        exact (absorb lΨ hlΨ (n - 1 - s.i) (fun h => contr_of_mult hn h₁ (by omega))
          ((absorb lΨ hlΨ s.i (fun h => contr_of_mult hn h₁ (by omega))
              (G.cast (Δ := optM s.i Ψ₁ + Ψ₁ + (optM (n - 1 - s.i) Ψ₁ + (s.Ψa + s.Ψb)))
                (by ms_count))).cast
            (Δ := optM (n - 1 - s.i) Ψ₁ + Ψ₁ + (s.Ψa + s.Ψb)) (by ms_count))).cast
          (by ms_count [hp₃])
    else
      have hp := head_other hΔ hP
      let s := split hp.2
      have hmem := hp.1
      have hp₃ := s.hp₃
      have hk₁ : s.i ≠ 0 → m' ≤ 𝒜.1 := fun h => hΓ _ (mem_of_rep s.hp₁ h)
      (absorb₂ R.toDeriv.ctx R.toDeriv.ctx_spec s.i (n - s.i) (by have := s.hi; omega)
        (fun h₁' h₂' => contr_of_mult hn h₁ (by omega))
        ((impL (inst := inst)
            (DoI_add.2 ⟨DoI.optM (fun h => DoI.mono (hk₁ h) h₁), DoI.of_eq_add s.hp₁ hΓ⟩)
            (mcutOpt s.i (fun h => hn.2 (by have := s.hi; omega)) h₁ hk₁ R sz hsz E₁ s.hp₁)
            ((mcutOpt (n - s.i) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₂
                (Ψ' := ⟨m', Y⟩ ::ₘ s.Ψb) (by ms_count [s.hp₂])).cast
              (Δ := ⟨m', Y⟩ ::ₘ (optM (n - s.i) Ψ₁ + s.Ψb)) (by ms_count))).cast
          (Δ := optM s.i Ψ₁ + optM (n - s.i) Ψ₁ +
            ((⟨m', .Imp (imp := inst) X Y⟩ : MFormula M) ::ₘ (s.Ψa + s.Ψb))) (by ms_count))).cast
        (by ms_count [hp₃, eq_cons_sub hmem])
  | .tensorL (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .Tensor (tensor := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ ::ₘ ⟨m', Y⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | @tensorR Γa Γb _ _ _ _ D₁ D₂ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) (DoI_add.1 h₁).2 hk D₂
            (mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) (DoI_add.1 h₁).1 hk D₁ E₁'
              (Ψ₂ := optM (n - 1) (Γa + Γb) + ⟨m', Y⟩ ::ₘ Ψ₂) (by ms_count))
            (Ψ₂ := Γa + (optM (n - 1) (Γa + Γb) + Ψ₂)) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute1 (⟨m', X⟩ ::ₘ ⟨m', Y⟩ ::ₘ 0) hp.1
        (fun d => tensorL (inst := inst) (A := X) (B := Y) (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  | .oneL (m := m') (inst := inst) E₁ =>
    if hP : (⟨m', .One (one := inst)⟩ : MFormula M) = 𝒜 then by
      subst hP
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := Ψ₂) (head_principal hΔ rfl hn0)
      cases R with
      | oneR => exact E₁'.cast (by simp)
    else
      have hp := head_other hΔ hP
      commute1 0 hp.1 (fun d => oneL (inst := inst) (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  | .plusL (m := m') (inst := inst) (A := X) (B := Y) E₁ E₂ =>
    if hP : (⟨m', .Plus (plus := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ ::ₘ Ψ₂) (by ms_count [hp])
      have E₂' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₂
        (Ψ' := ⟨m', Y⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | plusR₁ D₁ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) h₁ hk D₁ E₁'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
      | plusR₂ D₁ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) h₁ hk D₁ E₂'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute2 (⟨m', X⟩ ::ₘ 0) (⟨m', Y⟩ ::ₘ 0) hp.1
        (fun d e => plusL (inst := inst) (d.cast (by ms_count)) (e.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
        (mcutE n hn0 hn h₁ hk R sz hsz E₂ (by ms_count [hp.2]))
  | .zeroL (m := m') (inst := inst) l =>
    if hP : (⟨m', .Zero (zero := inst)⟩ : MFormula M) = 𝒜 then by
      subst hP
      cases R
    else
      have hp := head_other hΔ hP
      (zeroL (inst := inst) (R.toDeriv.ctx ++ eraseN l 𝒜 n)).cast
        (by ms_count [R.toDeriv.ctx_spec, hp.2, eq_cons_sub hp.1])
  | .withL₁ (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .With (with_ := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨m', X⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | withR D₁ D₂ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨m', X⟩) 1 (Mult.one _) h₁ hk D₁ E₁'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute1 (⟨m', X⟩ ::ₘ 0) hp.1
        (fun d => withL₁ (inst := inst) (A := X) (B := Y) (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  | .withL₂ (m := m') (inst := inst) (A := X) (B := Y) E₁ =>
    if hP : (⟨m', .With (with_ := inst) X Y⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨m', Y⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | withR D₁ D₂ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨m', Y⟩) 1 (Mult.one _) h₁ hk D₂ E₁'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute1 (⟨m', Y⟩ ::ₘ 0) hp.1
        (fun d => withL₂ (inst := inst) (A := X) (B := Y) (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  | .upL (k := k') (m := m') (inst := inst) (h := hkm) (A := X) hkk E₁ =>
    if hP : (⟨m', .Up (up := inst) hkm X⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨k', X⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | upR _ D₁ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨k', X⟩) 1 (Mult.one _) (DoI.mono hkm h₁) hkk D₁ E₁'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute1 (⟨k', X⟩ ::ₘ 0) hp.1
        (fun d => upL (inst := inst) (h := hkm) (A := X) hkk (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
  | .downL (m := m') (l := l) (inst := inst) (h := hml) (A := X) E₁ =>
    if hP : (⟨m', .Down (down := inst) hml X⟩ : MFormula M) = 𝒜 then by
      subst hP
      have hp := head_principal hΔ rfl hn0
      obtain ⟨lΨ, hlΨ⟩ : {l : List (MFormula M) // (l : Multiset _) = Ψ₁} :=
        ⟨R.toDeriv.ctx, R.toDeriv.ctx_spec⟩
      have E₁' := mcutOpt (n - 1) (fun h => hn.2 (by omega)) h₁ (fun _ => by exact hk) R sz hsz E₁
        (Ψ' := ⟨l, X⟩ ::ₘ Ψ₂) (by ms_count [hp])
      cases R with
      | downR _ hΨ D₁ =>
        exact absorb lΨ hlΨ (n - 1) (fun h => contr_of_mult hn h₁ (by omega))
          ((mcut (𝒜 := ⟨l, X⟩) 1 (Mult.one _) hΨ (le_trans hk hml) D₁ E₁'
            (Ψ₂ := optM (n - 1) Ψ₁ + Ψ₂) (by ms_count)).cast (by ms_count))
    else
      have hp := head_other hΔ hP
      commute1 (⟨l, X⟩ ::ₘ 0) hp.1
        (fun d => downL (inst := inst) (h := hml) (A := X) (d.cast (by ms_count)))
        (mcutE n hn0 hn h₁ hk R sz hsz E₁ (by ms_count [hp.2]))
termination_by (𝒜.2.size, sz, E.size, 0)
decreasing_by all_goals decreasing_mcut_ms

/-- Multicut of `c` copies, where `c = 0` means no cut at all. -/
def mcutOpt {𝒜 𝒞 : MFormula M} {Ψ₁ Ψ' Γ : Multiset (MFormula M)} (c : Nat)
    (hc : 2 ≤ c → 𝖢 ∈ σ 𝒜.1) (h₁ : Ψ₁ ≥ₘₛ 𝒜.1) (hk : c ≠ 0 → 𝒞.1 ≤ 𝒜.1)
    (R : RightD Ψ₁ 𝒜) (sz : Nat) (hsz : R.size ≤ sz)
    (E : Deriv false Γ 𝒞) (h : Γ = Ψ' + Multiset.replicate c 𝒜) :
    Deriv false (optM c Ψ₁ + Ψ') 𝒞 :=
  match c, hc, hk, h with
  | 0, _, _, h => E.cast (by simpa using h)
  | c + 1, hc, hk, h =>
    mcutE (c + 1) (by omega) ⟨fun h => absurd h (by omega), hc⟩ h₁ (hk (by omega)) R sz hsz E h
termination_by (𝒜.2.size, sz, E.size, 1)
decreasing_by all_goals decreasing_mcut_ms

end

/-- **Cut elimination** (Theorem 2): every derivation can be turned into a cut-free one. -/
def cutElim {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : Deriv true Γ 𝒞 → Deriv false Γ 𝒞
  | .id 𝒜 => .id 𝒜
  | .cut (Γ₂ := Γ₂) (𝒜 := 𝒜) _ h₁ hk D E =>
    mcut 1 (Mult.one _) h₁ hk (cutElim D) (cutElim E) (Ψ₂ := Γ₂) (by ms_count)
  | .weaken h D => .weaken h (cutElim D)
  | .contract h D => .contract h (cutElim D)
  | .impR D => .impR (cutElim D)
  | .impL h D E => .impL h (cutElim D) (cutElim E)
  | .tensorR D E => .tensorR (cutElim D) (cutElim E)
  | .tensorL D => .tensorL (cutElim D)
  | .oneR => .oneR
  | .oneL D => .oneL (cutElim D)
  | .plusR₁ D => .plusR₁ (cutElim D)
  | .plusR₂ D => .plusR₂ (cutElim D)
  | .plusL D E => .plusL (cutElim D) (cutElim E)
  | .zeroL l => .zeroL l
  | .withR D E => .withR (cutElim D) (cutElim E)
  | .withL₁ D => .withL₁ (cutElim D)
  | .withL₂ D => .withL₂ (cutElim D)
  | .topR l => .topR l
  | .upR h D => .upR h (cutElim D)
  | .upL h D => .upL h (cutElim D)
  | .downR h hΓ D => .downR h hΓ (cutElim D)
  | .downL D => .downL (cutElim D)

/-- The cut rule is admissible in the cut-free system. -/
def cutAdmissible {Γ₁ Γ₂ : Multiset (MFormula M)} {𝒜 𝒞 : MFormula M}
    (h₁ : Γ₁ ≥ₘₛ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1)
    (D : Deriv false Γ₁ 𝒜) (E : Deriv false (𝒜 ::ₘ Γ₂) 𝒞) : Deriv false (Γ₁ + Γ₂) 𝒞 :=
  mcut 1 (Mult.one _) h₁ hk D E (by ms_count)

/-- Cut elimination, as a statement about provability. -/
theorem cut_elimination {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} :
    Nonempty (Deriv true Γ 𝒞) ↔ Nonempty (Deriv false Γ 𝒞) :=
  ⟨fun ⟨D⟩ => ⟨cutElim D⟩, fun ⟨D⟩ => ⟨D.toCut⟩⟩

end MS
