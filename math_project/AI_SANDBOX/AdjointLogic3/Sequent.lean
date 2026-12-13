import AI_SANDBOX.AdjointLogic3.Formula
import Mathlib.Data.List.Perm.Basic

/-!
# The sequent calculus ADJᴱ (Adjoint logic with explicit structural rules)

Derivations are data (`Type`), so that cut elimination can be stated and
implemented as a computable function `Deriv true Γ 𝒞 → Deriv false Γ 𝒞`.

* `Deriv c Γ 𝒞` : derivations of `Γ ⊢ 𝒞`; the `cut` rule is only available
  when `c = true`, so `Deriv false` is the type of cut-free derivations.
* Contexts are lists; exchange is an explicit rule `exch` (a `List.Perm`).
* Principal formulas of left rules (and of weakening / contraction) sit at the
  head of the context.
* `⊕` and `&` are binary, with nullary `0` and `⊤`, following `Formula`.
-/

open List Formula

set_option linter.unusedSectionVars false

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/-! ## Auxiliary list functions -/

/-- `optL c Ψ` is `Ψ` if `c ≠ 0` and `[]` otherwise. -/
def optL {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, Ψ => Ψ

@[simp] theorem optL_zero {α : Type} (Ψ : List α) : optL 0 Ψ = [] := rfl
@[simp] theorem optL_succ {α : Type} (c : Nat) (Ψ : List α) : optL (c + 1) Ψ = Ψ := rfl
@[simp] theorem optL_nil {α : Type} (c : Nat) : optL c ([] : List α) = [] := by
  cases c <;> rfl

theorem mem_optL {α : Type} {c : Nat} {Ψ : List α} {x : α} (h : x ∈ optL c Ψ) :
    c ≠ 0 ∧ x ∈ Ψ := by
  cases c with
  | zero => simp at h
  | succ c => exact ⟨by omega, h⟩

/-- erase `k` copies of `a` from `l`. -/
def eraseN {α : Type} [BEq α] (l : List α) (a : α) : Nat → List α
  | 0 => l
  | k + 1 => (eraseN l a k).erase a

theorem count_eraseN {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a x : α) (k : Nat) :
    count x (eraseN l a k) = count x l - if (a == x) = true then k else 0 := by
  induction k with
  | zero => simp [eraseN]
  | succ k ih =>
    simp only [eraseN, List.count_erase, ih]
    split <;> omega

/-- Prove a goal `l₁.Perm l₂` by comparing the number of occurrences of every element.
`perm_count [h₁, …, hₙ]` additionally uses the permutations `hᵢ : l ~ l'`. -/
syntax "perm_count" (" [" term,* "]")? : tactic

/-- the arithmetic part of `perm_count` -/
macro "perm_count_finish" : tactic => `(tactic|
  (simp only [List.count_append, List.count_cons, List.count_replicate, List.count_nil,
      List.count_erase, count_eraseN, beq_iff_eq, optL_nil, List.append_eq, List.nil_append,
      List.append_nil] at *
   all_goals first
     | omega
     | (split_ifs at * <;> (try subst_vars) <;>
         first | omega | (exfalso; contradiction) | simp_all)))

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| perm_count $[ [$hs,*] ]?) => do
    evalTactic (← `(tactic| refine List.perm_iff_count.2 (fun x => ?_)))
    withMainContext do
      let tgt ← instantiateMVars (← (← getMainGoal).getType)
      let some (_, lhs, _) := tgt.eq? | throwError "perm_count: unexpected goal {tgt}"
      let args := lhs.getAppArgs
      unless lhs.isAppOfArity ``List.count 4 do throwError "perm_count: unexpected goal {tgt}"
      let (α, inst, x) := (args[0]!, args[1]!, args[2]!)
      for h in (hs.map (·.getElems)).getD #[] do
        let e ← Term.elabTerm h none
        Term.synthesizeSyntheticMVarsNoPostponing
        let pf ← mkAppOptM ``List.Perm.count_eq #[some α, some inst, none, none, some e, some x]
        liftMetaTactic fun g => do
          let g ← g.assert `_hperm (← inferType pf) pf
          let (_, g) ← g.intro1P
          return [g]
    evalTactic (← `(tactic| perm_count_finish))

/-! ## Multiplicities `μ(m)` -/

/-- `Mult m n` is `n ∈ μ(m)`: `n = 0` needs weakening, `n ≥ 2` needs contraction. -/
def Mult (m : M) (n : Nat) : Prop := (n = 0 → 𝖶 ∈ σ m) ∧ (2 ≤ n → 𝖢 ∈ σ m)

theorem Mult.one (m : M) : Mult m 1 := ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem sigma_mono {a b : M} (h : a ≤ b) {l : StLabel} (hl : l ∈ σ a) : l ∈ σ b :=
  σ.monotone h hl

/-! ## Lemmas on the declaration of independence -/

@[simp] theorem DoI_nil {k : M} : ([] : List (MFormula M)) ≥ₘ k := fun _ h => by simp at h

@[simp] theorem DoI_cons {k : M} {a : MFormula M} {Γ : List (MFormula M)} :
    (a :: Γ ≥ₘ k) ↔ k ≤ a.1 ∧ Γ ≥ₘ k := by
  constructor
  · intro h; exact ⟨h a (by simp), fun x hx => h x (by simp [hx])⟩
  · rintro ⟨h1, h2⟩ x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem DoI.of_perm {k : M} {Γ Δ : List (MFormula M)} (hp : Γ.Perm Δ) (h : Δ ≥ₘ k) : Γ ≥ₘ k :=
  fun x hx => h x (hp.subset hx)

theorem DoI.of_perm_left {k : M} {Γ Ψ L : List (MFormula M)} (hp : Γ.Perm (Ψ ++ L))
    (h : Γ ≥ₘ k) : Ψ ≥ₘ k :=
  fun x hx => h x (hp.symm.subset (List.mem_append_left _ hx))

theorem DoI.mono {k k' : M} {Γ : List (MFormula M)} (hk : k' ≤ k) (h : Γ ≥ₘ k) : Γ ≥ₘ k' :=
  fun x hx => le_trans hk (h x hx)

theorem DoI.optL {k : M} {c : Nat} {Ψ : List (MFormula M)} (h : c ≠ 0 → Ψ ≥ₘ k) :
    optL c Ψ ≥ₘ k := fun x hx => let ⟨hc, hx⟩ := mem_optL hx; h hc x hx

/-! ## Derivations -/

/-- Derivations of ADJᴱ. The rule `cut` is only available when `c = true`. -/
inductive Deriv (c : Bool) : List (MFormula M) → MFormula M → Type where
  | id (𝒜 : MFormula M) : Deriv c [𝒜] 𝒜
  | cut {Γ₁ Γ₂ : List (MFormula M)} {𝒜 𝒞 : MFormula M} (hc : c = true)
      (h₁ : Γ₁ ≥ₘ 𝒜.1) (hk : 𝒞.1 ≤ 𝒜.1) :
      Deriv c Γ₁ 𝒜 → Deriv c (𝒜 :: Γ₂) 𝒞 → Deriv c (Γ₁ ++ Γ₂) 𝒞
  | weaken {Γ : List (MFormula M)} {𝒜 𝒞 : MFormula M} (h : 𝖶 ∈ σ 𝒜.1) :
      Deriv c Γ 𝒞 → Deriv c (𝒜 :: Γ) 𝒞
  | contract {Γ : List (MFormula M)} {𝒜 𝒞 : MFormula M} (h : 𝖢 ∈ σ 𝒜.1) :
      Deriv c (𝒜 :: 𝒜 :: Γ) 𝒞 → Deriv c (𝒜 :: Γ) 𝒞
  | exch {Γ Δ : List (MFormula M)} {𝒞 : MFormula M} (h : Γ.Perm Δ) :
      Deriv c Γ 𝒞 → Deriv c Δ 𝒞
  | impR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m} :
      Deriv c (⟨m, A⟩ :: Γ) ⟨m, B⟩ → Deriv c Γ ⟨m, .Imp (imp := inst) A B⟩
  | impL {Γ₁ Γ₂ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m}
      {𝒞 : MFormula M} (h : Γ₁ ≥ₘ m) :
      Deriv c Γ₁ ⟨m, A⟩ → Deriv c (⟨m, B⟩ :: Γ₂) 𝒞 →
      Deriv c (⟨m, .Imp (imp := inst) A B⟩ :: (Γ₁ ++ Γ₂)) 𝒞
  | tensorR {Γ₁ Γ₂ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor} {A B : Formula m} :
      Deriv c Γ₁ ⟨m, A⟩ → Deriv c Γ₂ ⟨m, B⟩ →
      Deriv c (Γ₁ ++ Γ₂) ⟨m, .Tensor (tensor := inst) A B⟩
  | tensorL {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ :: ⟨m, B⟩ :: Γ) 𝒞 → Deriv c (⟨m, .Tensor (tensor := inst) A B⟩ :: Γ) 𝒞
  | oneR {m : M} {inst : Allow (𝒪 m).one} : Deriv c [] ⟨m, .One (one := inst)⟩
  | oneL {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).one} {𝒞 : MFormula M} :
      Deriv c Γ 𝒞 → Deriv c (⟨m, .One (one := inst)⟩ :: Γ) 𝒞
  | plusR₁ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv c Γ ⟨m, A⟩ → Deriv c Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusR₂ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv c Γ ⟨m, B⟩ → Deriv c Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusL {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ :: Γ) 𝒞 → Deriv c (⟨m, B⟩ :: Γ) 𝒞 →
      Deriv c (⟨m, .Plus (plus := inst) A B⟩ :: Γ) 𝒞
  | zeroL {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).zero} {𝒞 : MFormula M} :
      Deriv c (⟨m, .Zero (zero := inst)⟩ :: Γ) 𝒞
  | withR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m} :
      Deriv c Γ ⟨m, A⟩ → Deriv c Γ ⟨m, B⟩ → Deriv c Γ ⟨m, .With (with_ := inst) A B⟩
  | withL₁ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, A⟩ :: Γ) 𝒞 → Deriv c (⟨m, .With (with_ := inst) A B⟩ :: Γ) 𝒞
  | withL₂ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m}
      {𝒞 : MFormula M} :
      Deriv c (⟨m, B⟩ :: Γ) 𝒞 → Deriv c (⟨m, .With (with_ := inst) A B⟩ :: Γ) 𝒞
  | topR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).top} :
      Deriv c Γ ⟨m, .Top (top := inst)⟩
  | upR {Γ : List (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} (h : k ≤ m) {A : Formula k} :
      Deriv c Γ ⟨k, A⟩ → Deriv c Γ ⟨m, .Up (up := inst) h A⟩
  | upL {Γ : List (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} {h : k ≤ m} {A : Formula k}
      {𝒞 : MFormula M} (hk : 𝒞.1 ≤ k) :
      Deriv c (⟨k, A⟩ :: Γ) 𝒞 → Deriv c (⟨m, .Up (up := inst) h A⟩ :: Γ) 𝒞
  | downR {Γ : List (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} (h : m ≤ l) {A : Formula l}
      (hΓ : Γ ≥ₘ l) :
      Deriv c Γ ⟨l, A⟩ → Deriv c Γ ⟨m, .Down (down := inst) h A⟩
  | downL {Γ : List (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} {h : m ≤ l} {A : Formula l}
      {𝒞 : MFormula M} :
      Deriv c (⟨l, A⟩ :: Γ) 𝒞 → Deriv c (⟨m, .Down (down := inst) h A⟩ :: Γ) 𝒞

namespace Deriv

/-- The number of rules in a derivation. -/
def size {c : Bool} {Γ : List (MFormula M)} {𝒞 : MFormula M} : Deriv c Γ 𝒞 → Nat
  | id _ => 1
  | cut _ _ _ D E => D.size + E.size + 1
  | weaken _ D => D.size + 1
  | contract _ D => D.size + 1
  | exch _ D => D.size + 1
  | impR D => D.size + 1
  | impL _ D E => D.size + E.size + 1
  | tensorR D E => D.size + E.size + 1
  | tensorL D => D.size + 1
  | oneR => 1
  | oneL D => D.size + 1
  | plusR₁ D => D.size + 1
  | plusR₂ D => D.size + 1
  | plusL D E => D.size + E.size + 1
  | zeroL => 1
  | withR D E => D.size + E.size + 1
  | withL₁ D => D.size + 1
  | withL₂ D => D.size + 1
  | topR => 1
  | upR _ D => D.size + 1
  | upL _ D => D.size + 1
  | downR _ _ D => D.size + 1
  | downL D => D.size + 1

/-- Every cut-free derivation is a derivation. -/
def toCut {c : Bool} {Γ : List (MFormula M)} {𝒞 : MFormula M} : Deriv false Γ 𝒞 → Deriv c Γ 𝒞
  | id 𝒜 => id 𝒜
  | cut hc _ _ _ _ => nomatch hc
  | weaken h D => weaken h D.toCut
  | contract h D => contract h D.toCut
  | exch h D => exch h D.toCut
  | impR D => impR D.toCut
  | impL h D E => impL h D.toCut E.toCut
  | tensorR D E => tensorR D.toCut E.toCut
  | tensorL D => tensorL D.toCut
  | oneR => oneR
  | oneL D => oneL D.toCut
  | plusR₁ D => plusR₁ D.toCut
  | plusR₂ D => plusR₂ D.toCut
  | plusL D E => plusL D.toCut E.toCut
  | zeroL => zeroL
  | withR D E => withR D.toCut E.toCut
  | withL₁ D => withL₁ D.toCut
  | withL₂ D => withL₂ D.toCut
  | topR => topR
  | upR h D => upR h D.toCut
  | upL h D => upL h D.toCut
  | downR h hΓ D => downR h hΓ D.toCut
  | downL D => downL D.toCut

variable {c : Bool} [DecidableEq M]

/-- Weaken a whole context, all of whose formulas admit weakening. -/
def weakenAll : (Ψ : List (MFormula M)) → {Γ : List (MFormula M)} → {𝒞 : MFormula M} →
    (∀ x ∈ Ψ, 𝖶 ∈ σ x.1) → Deriv c Γ 𝒞 → Deriv c (Ψ ++ Γ) 𝒞
  | [], _, _, _, D => D
  | x :: Ψ, _, _, h, D => weaken (h x (by simp)) (weakenAll Ψ (fun y hy => h y (by simp [hy])) D)

/-- Contract a duplicated context, all of whose formulas admit contraction. -/
def contractDup : (Ψ : List (MFormula M)) → {Γ : List (MFormula M)} → {𝒞 : MFormula M} →
    (∀ x ∈ Ψ, 𝖢 ∈ σ x.1) → Deriv c (Ψ ++ Ψ ++ Γ) 𝒞 → Deriv c (Ψ ++ Γ) 𝒞
  | [], _, _, _, D => D
  | x :: Ψ, Γ, _, h, D =>
    let D₁ : Deriv c (x :: x :: (Ψ ++ Ψ ++ Γ)) _ := exch (by perm_count) D
    let D₂ := contract (h x (by simp)) D₁
    let D₃ : Deriv c (Ψ ++ Ψ ++ (x :: Γ)) _ := exch (by perm_count) D₂
    exch (by perm_count) (contractDup Ψ (fun y hy => h y (by simp [hy])) D₃)

/-- Contract `n ≥ 1` copies of a formula into one. -/
def contractRep {𝒜 𝒞 : MFormula M} {Γ : List (MFormula M)} :
    (n : Nat) → n ≠ 0 → (2 ≤ n → 𝖢 ∈ σ 𝒜.1) →
    Deriv c (replicate n 𝒜 ++ Γ) 𝒞 → Deriv c (𝒜 :: Γ) 𝒞
  | 0, h, _, _ => absurd rfl h
  | 1, _, _, D => D
  | n + 2, _, hC, D =>
    contractRep (n + 1) (by omega) (fun _ => hC (by omega)) (contract (hC (by omega)) D)

/-- Absorb an optional extra copy of `Ψ` by contraction. -/
def absorb {Ψ Γ : List (MFormula M)} {𝒞 : MFormula M} (n : Nat)
    (hC : n ≠ 0 → ∀ x ∈ Ψ, 𝖢 ∈ σ x.1) (D : Deriv c (optL n Ψ ++ Ψ ++ Γ) 𝒞) :
    Deriv c (Ψ ++ Γ) 𝒞 :=
  match n, hC, D with
  | 0, _, D => D
  | _ + 1, hC, D => contractDup Ψ (hC (by omega)) D

/-- Absorb two optional copies of `Ψ`, at least one of which is present. -/
def absorb₂ {Ψ Γ : List (MFormula M)} {𝒞 : MFormula M} (i j : Nat) (hij : i + j ≠ 0)
    (hC : i ≠ 0 → j ≠ 0 → ∀ x ∈ Ψ, 𝖢 ∈ σ x.1) (D : Deriv c (optL i Ψ ++ optL j Ψ ++ Γ) 𝒞) :
    Deriv c (Ψ ++ Γ) 𝒞 :=
  match i, j, hij, hC, D with
  | 0, 0, hij, _, _ => absurd rfl hij
  | 0, _ + 1, _, _, D => D
  | _ + 1, 0, _, _, D => exch (by simp) D
  | _ + 1, _ + 1, _, hC, D => contractDup Ψ (hC (by omega) (by omega)) D

end Deriv

/-! ## Right rules, as a separate view

`RightD Γ 𝒜` is a cut-free derivation of `Γ ⊢ 𝒜` ending in a right rule. -/

inductive RightD : List (MFormula M) → MFormula M → Type where
  | impR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).imp} {A B : Formula m} :
      Deriv false (⟨m, A⟩ :: Γ) ⟨m, B⟩ → RightD Γ ⟨m, .Imp (imp := inst) A B⟩
  | tensorR {Γ₁ Γ₂ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).tensor} {A B : Formula m} :
      Deriv false Γ₁ ⟨m, A⟩ → Deriv false Γ₂ ⟨m, B⟩ →
      RightD (Γ₁ ++ Γ₂) ⟨m, .Tensor (tensor := inst) A B⟩
  | oneR {m : M} {inst : Allow (𝒪 m).one} : RightD [] ⟨m, .One (one := inst)⟩
  | plusR₁ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv false Γ ⟨m, A⟩ → RightD Γ ⟨m, .Plus (plus := inst) A B⟩
  | plusR₂ {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).plus} {A B : Formula m} :
      Deriv false Γ ⟨m, B⟩ → RightD Γ ⟨m, .Plus (plus := inst) A B⟩
  | withR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).with_} {A B : Formula m} :
      Deriv false Γ ⟨m, A⟩ → Deriv false Γ ⟨m, B⟩ → RightD Γ ⟨m, .With (with_ := inst) A B⟩
  | topR {Γ : List (MFormula M)} {m : M} {inst : Allow (𝒪 m).top} :
      RightD Γ ⟨m, .Top (top := inst)⟩
  | upR {Γ : List (MFormula M)} {k m : M} {inst : Allow (𝒪 m).up} (h : k ≤ m) {A : Formula k} :
      Deriv false Γ ⟨k, A⟩ → RightD Γ ⟨m, .Up (up := inst) h A⟩
  | downR {Γ : List (MFormula M)} {m l : M} {inst : Allow (𝒪 m).down} (h : m ≤ l) {A : Formula l}
      (hΓ : Γ ≥ₘ l) : Deriv false Γ ⟨l, A⟩ → RightD Γ ⟨m, .Down (down := inst) h A⟩

namespace RightD

def toDeriv {Γ : List (MFormula M)} {𝒜 : MFormula M} : RightD Γ 𝒜 → Deriv false Γ 𝒜
  | impR D => .impR D
  | tensorR D E => .tensorR D E
  | oneR => .oneR
  | plusR₁ D => .plusR₁ D
  | plusR₂ D => .plusR₂ D
  | withR D E => .withR D E
  | topR => .topR
  | upR h D => .upR h D
  | downR h hΓ D => .downR h hΓ D

def size {Γ : List (MFormula M)} {𝒜 : MFormula M} : RightD Γ 𝒜 → Nat
  | impR D => D.size + 1
  | tensorR D E => D.size + E.size + 1
  | oneR => 1
  | plusR₁ D => D.size + 1
  | plusR₂ D => D.size + 1
  | withR D E => D.size + E.size + 1
  | topR => 1
  | upR _ D => D.size + 1
  | downR _ _ D => D.size + 1

@[simp] theorem size_toDeriv {Γ : List (MFormula M)} {𝒜 : MFormula M} (R : RightD Γ 𝒜) :
    R.toDeriv.size = R.size := by
  cases R <;> rfl

end RightD

namespace Formula

/-- The number of connectives of a formula. -/
def size {m : M} : Formula m → Nat
  | Atom _ => 0
  | One => 0
  | Zero => 0
  | Top => 0
  | Imp A B => A.size + B.size + 1
  | Tensor A B => A.size + B.size + 1
  | Plus A B => A.size + B.size + 1
  | With A B => A.size + B.size + 1
  | Up _ A => A.size + 1
  | Down _ A => A.size + 1

end Formula
