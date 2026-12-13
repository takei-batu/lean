import AI_SANDBOX.AdjointLogic3.Sequent
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Count

/-!
# ADJᴱ with multiset contexts

The same calculus as `AdjointIkadai.Sequent`, but the antecedent of a sequent is a
`Multiset`, so that exchange is built into the notion of context and there is no
exchange rule. Derivations are data (`Type`), and `Deriv.cast` transports a derivation
along an equality of multisets.

Functions that walk through the elements of a multiset in order cannot be computable
(a `Multiset` is a quotient of lists), but weakening or contracting a whole context
needs exactly that. We therefore make sure that the context of every derivation can be
*computed* as a list (`Deriv.ctx`): the only rules whose context is not determined by
their premises, `⊤R` and `0L`, record their context as a list.
-/

open Formula

set_option linter.unusedSectionVars false

namespace MS

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/-! ## Auxiliary definitions -/

/-- The declaration of independence for multiset contexts. -/
def DoI (Γ : Multiset (MFormula M)) (k : M) : Prop := ∀ 𝒜 ∈ Γ, k ≤ 𝒜.1

/-- `Γ ≥ₘₛ k`: every formula in `Γ` has mode `≥ k`. -/
infix:50 " ≥ₘₛ " => DoI

@[simp] theorem DoI_zero {k : M} : (0 : Multiset (MFormula M)) ≥ₘₛ k := fun _ h => by simp at h

@[simp] theorem DoI_cons {k : M} {a : MFormula M} {Γ : Multiset (MFormula M)} :
    (a ::ₘ Γ ≥ₘₛ k) ↔ k ≤ a.1 ∧ Γ ≥ₘₛ k := by
  simp [DoI]

@[simp] theorem DoI_add {k : M} {Γ Δ : Multiset (MFormula M)} :
    (Γ + Δ ≥ₘₛ k) ↔ Γ ≥ₘₛ k ∧ Δ ≥ₘₛ k := by
  simp only [DoI, Multiset.mem_add]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem DoI.of_eq_add {k : M} {Γ Ψ L : Multiset (MFormula M)} (hp : Γ = Ψ + L)
    (h : Γ ≥ₘₛ k) : Ψ ≥ₘₛ k := (DoI_add.1 (hp ▸ h)).1

theorem DoI.mono {k k' : M} {Γ : Multiset (MFormula M)} (hk : k' ≤ k) (h : Γ ≥ₘₛ k) : Γ ≥ₘₛ k' :=
  fun x hx => le_trans hk (h x hx)

/-- `optM c Ψ` is `Ψ` if `c ≠ 0` and `0` otherwise. -/
def optM {α : Type} : Nat → Multiset α → Multiset α
  | 0, _ => 0
  | _ + 1, Ψ => Ψ

@[simp] theorem optM_zero {α : Type} (Ψ : Multiset α) : optM 0 Ψ = 0 := rfl
@[simp] theorem optM_succ {α : Type} (c : Nat) (Ψ : Multiset α) : optM (c + 1) Ψ = Ψ := rfl
@[simp] theorem optM_nil {α : Type} (c : Nat) : optM c (0 : Multiset α) = 0 := by
  cases c <;> rfl

theorem DoI.optM {k : M} {c : Nat} {Ψ : Multiset (MFormula M)} (h : c ≠ 0 → Ψ ≥ₘₛ k) :
    optM c Ψ ≥ₘₛ k := by
  cases c with
  | zero => exact DoI_zero
  | succ c => exact h (by omega)

/-- Prove an equality of multisets by comparing the multiplicity of every element.
`ms_count [h₁, …, hₙ]` additionally uses the equalities of multisets `hᵢ`
(and arithmetic facts `hᵢ`). -/
syntax "ms_count" (" [" term,* "]")? : tactic

/-- the arithmetic part of `ms_count` -/
macro "ms_count_finish" : tactic => `(tactic|
  (simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate,
      Multiset.count_singleton, Multiset.count_zero, Multiset.count_sub, Multiset.coe_count,
      List.count_append, List.count_cons, List.count_nil, count_eraseN, beq_iff_eq,
      optM_nil] at *
   all_goals first
     | omega
     | (split_ifs at * <;> (try subst_vars) <;>
         first | omega | (exfalso; contradiction) | simp_all)))

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| ms_count $[ [$hs,*] ]?) => do
    evalTactic (← `(tactic| refine Multiset.ext.2 (fun x => ?_)))
    withMainContext do
      let tgt ← instantiateMVars (← (← getMainGoal).getType)
      let some (_, lhs, _) := tgt.eq? | throwError "ms_count: unexpected goal {tgt}"
      unless lhs.isAppOfArity ``Multiset.count 4 do throwError "ms_count: unexpected goal {tgt}"
      let cnt := lhs.appFn!
      for h in (hs.map (·.getElems)).getD #[] do
        let e ← instantiateMVars (← Term.elabTerm h none)
        let ty ← whnfR (← instantiateMVars (← inferType e))
        let pf ← if ty.isAppOfArity ``Eq 3 then mkCongrArg cnt e else pure e
        liftMetaTactic fun g => do
          let g ← g.assert `_hcount (← inferType pf) pf
          let (_, g) ← g.intro1P
          return [g]
    evalTactic (← `(tactic| ms_count_finish))

/-! ## Derivations -/

/-- Derivations of ADJᴱ with multiset contexts. `cut` is only available when `c = true`. -/
inductive Deriv (c : Bool) : Multiset (MFormula M) → MFormula M → Type where
  | id (𝒜 : MFormula M) : Deriv c {𝒜} 𝒜
  | cut {Γ₁ Γ₂ : Multiset (MFormula M)} {𝒜 𝒞 : MFormula M} (hc : c = true)
      (h₁ : Γ₁ ≥ₘₛ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1) :
      Deriv c Γ₁ 𝒜 → Deriv c (𝒜 ::ₘ Γ₂) 𝒞 → Deriv c (Γ₁ + Γ₂) 𝒞
  | weaken {Γ : Multiset (MFormula M)} {𝒜 𝒞 : MFormula M} (h : 𝖶 ∈ σ 𝒜.1) :
      Deriv c Γ 𝒞 → Deriv c (𝒜 ::ₘ Γ) 𝒞
  | contract {Γ : Multiset (MFormula M)} {𝒜 𝒞 : MFormula M} (h : 𝖢 ∈ σ 𝒜.1) :
      Deriv c (𝒜 ::ₘ 𝒜 ::ₘ Γ) 𝒞 → Deriv c (𝒜 ::ₘ Γ) 𝒞
  | impR {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m} :
      Deriv c (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩ → Deriv c Γ ⟨m, .Imp (imp := inst) A B⟩
  | impL {Γ₁ Γ₂ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m}
      {𝒞 : MFormula M} (h : Γ₁ ≥ₘₛ m) :
      Deriv c Γ₁ ⟨m, A⟩ → Deriv c (⟨m, B⟩ ::ₘ Γ₂) 𝒞 →
      Deriv c (⟨m, .Imp (imp := inst) A B⟩ ::ₘ (Γ₁ + Γ₂)) 𝒞
  | tensorR {Γ₁ Γ₂ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor}
      {A B : Formula m} :
      Deriv c Γ₁ ⟨m, A⟩ → Deriv c Γ₂ ⟨m, B⟩ →
      Deriv c (Γ₁ + Γ₂) ⟨m, .Tensor (tensor := inst) A B⟩
  | tensorL {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, .Tensor (tensor := inst) A B⟩ ::ₘ Γ) 𝒞
  | oneR {m : M} {inst : Allow (𝒪 m).one} : Deriv c 0 ⟨m, .One (one := inst)⟩
  | oneL {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).one} {𝒞 : MFormula M} :
      Deriv c Γ 𝒞 → Deriv c (⟨m, .One (one := inst)⟩ ::ₘ Γ) 𝒞
  | plusR₁ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv c Γ ⟨m, A⟩ → Deriv c Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusR₂ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv c Γ ⟨m, B⟩ → Deriv c Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusL {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, B⟩ ::ₘ Γ) 𝒞 →
      Deriv c (⟨m, .Plus (plus := inst) A B⟩ ::ₘ Γ) 𝒞
  /-- `0L`; the context is recorded as a list. -/
  | zeroL {m : M} {inst : Allow (𝒪 m).zero} {𝒞 : MFormula M} (l : List (MFormula M)) :
      Deriv c (⟨m, .Zero (zero := inst)⟩ ::ₘ (l : Multiset (MFormula M))) 𝒞
  | withR {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m} :
      Deriv c Γ ⟨m, A⟩ → Deriv c Γ ⟨m, B⟩ → Deriv c Γ ⟨m, .With (with_ := inst) A B⟩
  | withL₁ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, .With (with_ := inst) A B⟩ ::ₘ Γ) 𝒞
  | withL₂ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, B⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, .With (with_ := inst) A B⟩ ::ₘ Γ) 𝒞
  /-- `⊤R`; the context is recorded as a list. -/
  | topR {m : M} {inst : Allow (𝒪 m).top} (l : List (MFormula M)) :
      Deriv c (l : Multiset (MFormula M)) ⟨m, .Top (top := inst)⟩
  | upR {Γ : Multiset (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} (h : k ≤ m)
      {A : Formula k} :
      Deriv c Γ ⟨k, A⟩ → Deriv c Γ ⟨m, .Up (up := inst) h A⟩
  | upL {Γ : Multiset (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} {h : k ≤ m}
      {A : Formula k} {𝒞 : MFormula M} (hk : 𝒞.1 ≤ k) :
      Deriv c (⟨k, A⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, .Up (up := inst) h A⟩ ::ₘ Γ) 𝒞
  | downR {Γ : Multiset (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} (h : m ≤ l)
      {A : Formula l} (hΓ : Γ ≥ₘₛ l) :
      Deriv c Γ ⟨l, A⟩ → Deriv c Γ ⟨m, .Down (down := inst) h A⟩
  | downL {Γ : Multiset (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} {h : m ≤ l}
      {A : Formula l} {𝒞 : MFormula M} :
      Deriv c (⟨l, A⟩ ::ₘ Γ) 𝒞 → Deriv c (⟨m, .Down (down := inst) h A⟩ ::ₘ Γ) 𝒞

namespace Deriv

variable {c : Bool}

/-- Transport a derivation along an equality of contexts. -/
def cast {Γ Δ : Multiset (MFormula M)} {𝒞 : MFormula M} (h : Γ = Δ) (D : Deriv c Γ 𝒞) :
    Deriv c Δ 𝒞 := h ▸ D

/-- The number of rules in a derivation. -/
def size {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : Deriv c Γ 𝒞 → Nat
  | id _ => 1
  | cut _ _ _ D E => D.size + E.size + 1
  | weaken _ D => D.size + 1
  | contract _ D => D.size + 1
  | impR D => D.size + 1
  | impL _ D E => D.size + E.size + 1
  | tensorR D E => D.size + E.size + 1
  | tensorL D => D.size + 1
  | oneR => 1
  | oneL D => D.size + 1
  | plusR₁ D => D.size + 1
  | plusR₂ D => D.size + 1
  | plusL D E => D.size + E.size + 1
  | zeroL _ => 1
  | withR D E => D.size + E.size + 1
  | withL₁ D => D.size + 1
  | withL₂ D => D.size + 1
  | topR _ => 1
  | upR _ D => D.size + 1
  | upL _ D => D.size + 1
  | downR _ _ D => D.size + 1
  | downL D => D.size + 1

/-- Every cut-free derivation is a derivation. -/
def toCut {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : Deriv false Γ 𝒞 → Deriv c Γ 𝒞
  | id 𝒜 => id 𝒜
  | cut hc _ _ _ _ => nomatch hc
  | weaken h D => weaken h D.toCut
  | contract h D => contract h D.toCut
  | impR D => impR D.toCut
  | impL h D E => impL h D.toCut E.toCut
  | tensorR D E => tensorR D.toCut E.toCut
  | tensorL D => tensorL D.toCut
  | oneR => oneR
  | oneL D => oneL D.toCut
  | plusR₁ D => plusR₁ D.toCut
  | plusR₂ D => plusR₂ D.toCut
  | plusL D E => plusL D.toCut E.toCut
  | zeroL l => zeroL l
  | withR D E => withR D.toCut E.toCut
  | withL₁ D => withL₁ D.toCut
  | withL₂ D => withL₂ D.toCut
  | topR l => topR l
  | upR h D => upR h D.toCut
  | upL h D => upL h D.toCut
  | downR h hΓ D => downR h hΓ D.toCut
  | downL D => downL D.toCut

variable [DecidableEq M]

/-- The context of a derivation, computed as a list. -/
def ctx {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} : Deriv c Γ 𝒞 → List (MFormula M)
  | id 𝒜 => [𝒜]
  | cut (𝒜 := 𝒜) _ _ _ D E => D.ctx ++ E.ctx.erase 𝒜
  | weaken (𝒜 := 𝒜) _ D => 𝒜 :: D.ctx
  | contract (𝒜 := 𝒜) _ D => D.ctx.erase 𝒜
  | impR (m := m) (A := A) D => D.ctx.erase ⟨m, A⟩
  | impL (m := m) (inst := inst) (A := A) (B := B) _ D E =>
    ⟨m, .Imp (imp := inst) A B⟩ :: (D.ctx ++ E.ctx.erase ⟨m, B⟩)
  | tensorR D E => D.ctx ++ E.ctx
  | tensorL (m := m) (inst := inst) (A := A) (B := B) D =>
    ⟨m, .Tensor (tensor := inst) A B⟩ :: ((D.ctx.erase ⟨m, A⟩).erase ⟨m, B⟩)
  | oneR => []
  | oneL (m := m) (inst := inst) D => ⟨m, .One (one := inst)⟩ :: D.ctx
  | plusR₁ D => D.ctx
  | plusR₂ D => D.ctx
  | plusL (m := m) (inst := inst) (A := A) (B := B) D _ =>
    ⟨m, .Plus (plus := inst) A B⟩ :: D.ctx.erase ⟨m, A⟩
  | zeroL (m := m) (inst := inst) l => ⟨m, .Zero (zero := inst)⟩ :: l
  | withR D _ => D.ctx
  | withL₁ (m := m) (inst := inst) (A := A) (B := B) D =>
    ⟨m, .With (with_ := inst) A B⟩ :: D.ctx.erase ⟨m, A⟩
  | withL₂ (m := m) (inst := inst) (A := A) (B := B) D =>
    ⟨m, .With (with_ := inst) A B⟩ :: D.ctx.erase ⟨m, B⟩
  | topR l => l
  | upR _ D => D.ctx
  | upL (k := k) (m := m) (inst := inst) (h := h) (A := A) _ D =>
    ⟨m, .Up (up := inst) h A⟩ :: D.ctx.erase ⟨k, A⟩
  | downR _ _ D => D.ctx
  | downL (m := m) (l := l) (inst := inst) (h := h) (A := A) D =>
    ⟨m, .Down (down := inst) h A⟩ :: D.ctx.erase ⟨l, A⟩

@[simp] theorem ctx_spec {Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (D : Deriv c Γ 𝒞) :
    (D.ctx : Multiset (MFormula M)) = Γ := by
  induction D <;>
    simp_all [ctx, ← Multiset.coe_erase, ← Multiset.cons_coe, ← Multiset.coe_add,
      Multiset.erase_cons_head]

/-- Weaken a whole context (given as a list), all of whose formulas admit weakening. -/
def weakenAll : (l : List (MFormula M)) → {Γ : Multiset (MFormula M)} → {𝒞 : MFormula M} →
    (∀ x ∈ l, 𝖶 ∈ σ x.1) → Deriv c Γ 𝒞 → Deriv c ((l : Multiset _) + Γ) 𝒞
  | [], _, _, _, D => D.cast (by ms_count)
  | x :: l, _, _, h, D =>
    (weaken (h x (by simp)) (weakenAll l (fun y hy => h y (by simp [hy])) D)).cast
      (by ms_count)

/-- Contract a duplicated context (given as a list), all of whose formulas admit contraction. -/
def contractDup : (l : List (MFormula M)) → {Γ : Multiset (MFormula M)} → {𝒞 : MFormula M} →
    (∀ x ∈ l, 𝖢 ∈ σ x.1) → Deriv c ((l : Multiset _) + (l : Multiset _) + Γ) 𝒞 →
    Deriv c ((l : Multiset _) + Γ) 𝒞
  | [], _, _, _, D => D.cast (by ms_count)
  | x :: l, Γ, _, h, D =>
    let D₁ := contract (Γ := (l : Multiset _) + (l : Multiset _) + Γ) (h x (by simp)) (D.cast (by ms_count))
    (contractDup l (Γ := x ::ₘ Γ) (fun y hy => h y (by simp [hy])) (D₁.cast (by ms_count))).cast
      (by ms_count)

/-- Contract `n ≥ 1` copies of a formula into one. -/
def contractRep {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)} :
    (n : Nat) → n ≠ 0 → (2 ≤ n → 𝖢 ∈ σ 𝒜.1) →
    Deriv c (Multiset.replicate n 𝒜 + Γ) 𝒞 → Deriv c (𝒜 ::ₘ Γ) 𝒞
  | 0, h, _, _ => absurd rfl h
  | 1, _, _, D => D.cast (by ms_count)
  | n + 2, _, hC, D =>
    contractRep (n + 1) (by omega) (fun _ => hC (by omega))
      ((contract (Γ := Multiset.replicate n 𝒜 + Γ) (hC (by omega)) (D.cast (by ms_count))).cast
        (by ms_count))

/-- Absorb an optional extra copy of `Ψ` by contraction. -/
def absorb {Ψ Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (l : List (MFormula M))
    (hl : (l : Multiset _) = Ψ) (n : Nat)
    (hC : n ≠ 0 → ∀ x ∈ Ψ, 𝖢 ∈ σ x.1) (D : Deriv c (optM n Ψ + Ψ + Γ) 𝒞) :
    Deriv c (Ψ + Γ) 𝒞 :=
  match n, hC, D with
  | 0, _, D => D.cast (by simp)
  | _ + 1, hC, D =>
    (contractDup l (Γ := Γ) (fun x hx => hC (by omega) x (hl ▸ hx)) (D.cast (by subst hl; simp))).cast
      (by subst hl; rfl)

/-- Absorb two optional copies of `Ψ`, at least one of which is present. -/
def absorb₂ {Ψ Γ : Multiset (MFormula M)} {𝒞 : MFormula M} (l : List (MFormula M))
    (hl : (l : Multiset _) = Ψ) (i j : Nat) (hij : i + j ≠ 0)
    (hC : i ≠ 0 → j ≠ 0 → ∀ x ∈ Ψ, 𝖢 ∈ σ x.1) (D : Deriv c (optM i Ψ + optM j Ψ + Γ) 𝒞) :
    Deriv c (Ψ + Γ) 𝒞 :=
  match i, j, hij, hC, D with
  | 0, 0, hij, _, _ => absurd rfl hij
  | 0, _ + 1, _, _, D => D.cast (by simp)
  | _ + 1, 0, _, _, D => D.cast (by simp)
  | _ + 1, _ + 1, _, hC, D => absorb l hl 1 (fun _ => hC (by omega) (by omega)) D

end Deriv

/-! ## Right rules, as a separate view -/

/-- A cut-free derivation of `Γ ⊢ 𝒜` ending in a right rule. -/
inductive RightD : Multiset (MFormula M) → MFormula M → Type where
  | impR {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m} :
      Deriv false (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩ → RightD Γ ⟨m, .Imp (imp := inst) A B⟩
  | tensorR {Γ₁ Γ₂ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor}
      {A B : Formula m} :
      Deriv false Γ₁ ⟨m, A⟩ → Deriv false Γ₂ ⟨m, B⟩ →
      RightD (Γ₁ + Γ₂) ⟨m, .Tensor (tensor := inst) A B⟩
  | oneR {m : M} {inst : Allow (𝒪 m).one} : RightD 0 ⟨m, .One (one := inst)⟩
  | plusR₁ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv false Γ ⟨m, A⟩ → RightD Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusR₂ {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv false Γ ⟨m, B⟩ → RightD Γ ⟨m, .Plus (plus := inst) A B⟩
  | withR {Γ : Multiset (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m} :
      Deriv false Γ ⟨m, A⟩ → Deriv false Γ ⟨m, B⟩ → RightD Γ ⟨m, .With (with_ := inst) A B⟩
  | topR {m : M} {inst : Allow (𝒪 m).top} (l : List (MFormula M)) :
      RightD (l : Multiset (MFormula M)) ⟨m, .Top (top := inst)⟩
  | upR {Γ : Multiset (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} (h : k ≤ m)
      {A : Formula k} : Deriv false Γ ⟨k, A⟩ → RightD Γ ⟨m, .Up (up := inst) h A⟩
  | downR {Γ : Multiset (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} (h : m ≤ l)
      {A : Formula l} (hΓ : Γ ≥ₘₛ l) : Deriv false Γ ⟨l, A⟩ → RightD Γ ⟨m, .Down (down := inst) h A⟩

namespace RightD

def toDeriv {Γ : Multiset (MFormula M)} {𝒜 : MFormula M} : RightD Γ 𝒜 → Deriv false Γ 𝒜
  | impR D => .impR D
  | tensorR D E => .tensorR D E
  | oneR => .oneR
  | plusR₁ D => .plusR₁ D
  | plusR₂ D => .plusR₂ D
  | withR D E => .withR D E
  | topR l => .topR l
  | upR h D => .upR h D
  | downR h hΓ D => .downR h hΓ D

def size {Γ : Multiset (MFormula M)} {𝒜 : MFormula M} : RightD Γ 𝒜 → Nat
  | impR D => D.size + 1
  | tensorR D E => D.size + E.size + 1
  | oneR => 1
  | plusR₁ D => D.size + 1
  | plusR₂ D => D.size + 1
  | withR D E => D.size + E.size + 1
  | topR _ => 1
  | upR _ D => D.size + 1
  | downR _ _ D => D.size + 1

end RightD

end MS
