import Mathlib.Data.Multiset.AddSub
import MathProject.ProofTheory.Adjoint.Mode

/-!
# Adjoint Logic Formulas
-/

/- Formula for ADJ -/
variable {M : Type} [Preorder M] [HasOperator M] in
inductive Formula : M → Type where
  | Atom   {m : M} [atom : Allow (𝒪 m).atom]     : String → Formula m
  | Imp    {m : M} [imp : Allow (𝒪 m).imp]       : Formula m → Formula m → Formula m
  | Tensor {m : M} [tensor : Allow (𝒪 m).tensor] : Formula m → Formula m → Formula m
  | One    {m : M} [one : Allow (𝒪 m).one]       : Formula m
  | Plus   {m : M} [plus : Allow (𝒪 m).plus]     : Formula m → Formula m → Formula m
  | Zero   {m : M} [zero : Allow (𝒪 m).zero]     : Formula m
  | With   {m : M} [with_ : Allow (𝒪 m).with_]   : Formula m → Formula m → Formula m
  | Top    {m : M} [top : Allow (𝒪 m).top]       : Formula m
  | Up     {k m : M} [up : Allow (𝒪 m).up]       : k ≤ m → Formula k → Formula m
  | Down   {l m : M} [down : Allow (𝒪 m).down]   : m ≤ l → Formula l → Formula m

/- tuple Formula and Mode -/
@[pp_using_anonymous_constructor]
structure MFormula (M : Type) [Preorder M] [HasOperator M] where
  mode : M
  formula : Formula mode

namespace Formula
open List Multiset Formula

variable {M : Type} [Preorder M] [HasOperator M]

def getMode {m : M} : Formula m → M
  | Up (k := k) _ _ => k
  | Down (l := l) _ _ => l
  | _ => m

private def decPair {P Q R : Prop} (dP : Decidable P) (dQ : Decidable Q)
    (intro : P → Q → R) (elim : R → P ∧ Q) : Decidable R :=
  match dP, dQ with
  | isTrue p, isTrue q => isTrue (intro p q)
  | isFalse np, _ => isFalse (fun r => np (elim r).1)
  | _, isFalse nq => isFalse (fun r => nq (elim r).2)

/- Decidable Formula m -/
def decEq {m : M} [DecidableEq M] : (φ ψ : Formula m) → Decidable (φ = ψ) := by
  intro φ ψ
  cases φ <;> cases ψ
  -- Atom
  case Atom.Atom p _ q _ =>
    if h : p = q then
      exact isTrue (by rw [h])
    else
      exact isFalse (fun eq => by cases eq; exact h rfl)
  -- One, Zero, Top
  case One.One => exact isTrue rfl
  case Zero.Zero => exact isTrue rfl
  case Top.Top => exact isTrue rfl
  -- binary
  case Imp.Imp _ A B _ C D =>
    exact decPair (decEq A C) (decEq B D)
      (fun h1 h2 => by rw [h1, h2])
      (fun eq => by cases eq; exact ⟨rfl, rfl⟩)
  case Tensor.Tensor _ A B _ C D =>
    exact decPair (decEq A C) (decEq B D)
      (fun h1 h2 => by rw [h1, h2])
      (fun eq => by cases eq; exact ⟨rfl, rfl⟩)
  case Plus.Plus _ A B _ C D =>
    exact decPair (decEq A C) (decEq B D)
      (fun h1 h2 => by rw [h1, h2])
      (fun eq => by cases eq; exact ⟨rfl, rfl⟩)
  case With.With _ A B _ C D =>
    exact decPair (decEq A C) (decEq B D)
      (fun h1 h2 => by rw [h1, h2])
      (fun eq => by cases eq; exact ⟨rfl, rfl⟩)
  -- Up, Down
  case Up.Up k₁ A _ _ k₂ B _ _ =>
    if h : k₁ = k₂ then
      subst h
      match decEq A B with
      | isTrue eq => exact isTrue (by rw [eq])
      | isFalse eq => exact isFalse (fun eq' => by cases eq'; exact eq rfl)
    else
      exact isFalse (fun eq => h (congrArg Formula.getMode eq))
  case Down.Down l₁ A _ _ l₂ B _ _ =>
    if h : l₁ = l₂ then
      subst h
      match decEq A B with
      | isTrue eq => exact isTrue (by rw [eq])
      | isFalse eq => exact isFalse (fun eq' => by cases eq'; exact eq rfl)
    else
      exact isFalse (fun eq => h (congrArg Formula.getMode eq))
  all_goals
    exact isFalse (fun h => by cases h)
instance {m : M} [DecidableEq M] : DecidableEq (Formula m) := decEq

instance [DecidableEq M] : DecidableEq (MFormula M) := fun a b =>
  decidable_of_iff
    ((⟨a.mode, a.formula⟩ : Σ m : M, Formula m) = ⟨b.mode, b.formula⟩)
    (by cases a; cases b; exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩)

/- general Plus -/
def Plus_n {m : M} [zero : Allow (𝒪 m).zero] [plus : Allow (𝒪 m).plus] (ℱ : List (Formula m)) :
  Formula m :=
  match ℱ with
  | [] => .Zero (zero := zero)
  | A :: [] => A
  | A :: rest => .Plus A (Plus_n (zero := zero) rest)

/- general With -/
def With_n {m : M} [top : Allow (𝒪 m).top] [with_ : Allow (𝒪 m).with_] (ℱ : List (Formula m)) :
  Formula m :=
  match ℱ with
  | [] => .Top (top := top)
  | A :: [] => A
  | A :: rest => .With A (With_n (top := top) rest)

/- ToString Formula m -/
def toStringAux {m : M} (paren : Bool) : Formula m → String
  | .Atom (atom := _) p => p
  | .One (one := _) => "1"
  | .Zero (zero := _) => "0"
  | .Top (top := _) => "⊤"
  | .Imp (imp := _) A B =>
    let s := s!"{toStringAux true A} ⊸ {toStringAux true B}"
    if paren then s!"({s})" else s
  | .Tensor (tensor := _) A B =>
    let s := s!"{toStringAux true A} ⊗ {toStringAux true B}"
    if paren then s!"({s})" else s
  | .Plus (plus := _) A B =>
    let s := s!"{toStringAux true A} ⊕ {toStringAux true B}"
    if paren then s!"({s})" else s
  | .With (with_ := _) A B =>
    let s := s!"{toStringAux true A} & {toStringAux true B}"
    if paren then s!"({s})" else s
  | .Up (up := _) _ A => s!"↑ {toStringAux true A}"
  | .Down (down := _) _ A => s!"↓ {toStringAux true A}"

def toString {m : M} (A : Formula m) : String :=
  toStringAux false A

instance {m : M} : ToString (Formula m) where
  toString := Formula.toString

instance [ToString M] : ToString (MFormula M) where
  toString
  | ⟨m, .Up (k := k) (up := _) _ A⟩ => s!"↑ {Formula.toStringAux true A} : ({k}→{m})"
  | ⟨m, .Down (l := l) (down := _) _ A⟩ => s!"↓ {Formula.toStringAux true A} : ({l}→{m})"
  | ⟨m, A⟩ => s!"{Formula.toString A} : {m}"

-- /- encapsulation of mode -/
-- def hideMode {m : M} (A : Formula m) : Σ m : M, Formula m := ⟨m, A⟩

-- theorem mode_eq {m : M} (A : Formula m) : (hideMode A).1 = getMode A := by
--   rw[hideMode]
--   sorry

/-- Declaration of independence on `Multiset`: `Γ ≥ₘ k ↔ ∀ 𝒜 ∈ Γ, 𝒜.mode ≥ k`. -/
abbrev MDoI (Γ : Multiset (MFormula M)) (k : M) : Prop :=
  ∀ 𝒜 ∈ Γ, 𝒜.mode ≥ k

infix:50 " ≥ₘ " => MDoI

namespace MDoI

variable {m k : M} {φ : MFormula M} {Γ Γ₁ Γ₂ : Multiset (MFormula M)}

lemma zero : (0 : Multiset (MFormula M)) ≥ₘ m :=
  fun x hx => absurd hx (Multiset.notMem_zero x)

lemma singleton (hφ : φ.mode ≥ m) : ({φ} : Multiset (MFormula M)) ≥ₘ m := by
  intro x hx
  rw [Multiset.mem_singleton.mp hx]
  exact hφ

lemma head (h : (φ ::ₘ Γ) ≥ₘ m) : φ.mode ≥ m :=
  h φ (Multiset.mem_cons_self φ Γ)

lemma of_cons (h : (φ ::ₘ Γ) ≥ₘ m) : Γ ≥ₘ m :=
  fun x hx => h x (Multiset.mem_cons_of_mem hx)

lemma cons (hφ : φ.mode ≥ m) (hΓ : Γ ≥ₘ m) : (φ ::ₘ Γ) ≥ₘ m := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact hφ
  · exact hΓ x hx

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

lemma add_iff : (Γ₁ + Γ₂) ≥ₘ m ↔ Γ₁ ≥ₘ m ∧ Γ₂ ≥ₘ m :=
  ⟨fun h => ⟨h.of_add_left, h.of_add_right⟩, fun ⟨h₁, h₂⟩ => h₁.add h₂⟩

lemma mono (h : Γ ≥ₘ m) (hmk : m ≥ k) : Γ ≥ₘ k :=
  fun x hx => le_trans hmk (h x hx)

end MDoI

lemma Imp_eq {m : M} [Allow (𝒪 m).imp] {A B : Formula m} {C D : Formula m} :
  A.Imp B = C.Imp D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    injection h with _ hA hB
    exact ⟨hA, hB⟩
  · intro ⟨hA, hB⟩
    rw[hA, hB]

lemma Tensor_eq {m : M} [Allow (𝒪 m).tensor] {A B : Formula m} {C D : Formula m} :
  A.Tensor B = C.Tensor D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    injection h with _ hA hB
    exact ⟨hA, hB⟩
  · intro ⟨hA, hB⟩
    rw[hA, hB]

lemma Plus_eq {m : M} [Allow (𝒪 m).plus] {A B : Formula m} {C D : Formula m} :
  A.Plus B = C.Plus D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    injection h with _ hA hB
    exact ⟨hA, hB⟩
  · intro ⟨hA, hB⟩
    rw[hA, hB]

lemma With_eq {m : M} [Allow (𝒪 m).with_] {A B : Formula m} {C D : Formula m} :
  A.With B = C.With D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    injection h with _ hA hB
    exact ⟨hA, hB⟩
  · intro ⟨hA, hB⟩
    rw[hA, hB]

inductive SubFormula {M : Type} [Preorder M] [HasOperator M] : MFormula M → MFormula M → Prop where
| imp_left     {m : M} [Allow (𝒪 m).imp]    (A B : Formula m) : SubFormula ⟨m, A⟩ ⟨m, .Imp A B⟩
| imp_right    {m : M} [Allow (𝒪 m).imp]    (A B : Formula m) : SubFormula ⟨m, B⟩ ⟨m, .Imp A B⟩
| tensor_left  {m : M} [Allow (𝒪 m).tensor] (A B : Formula m) : SubFormula ⟨m, A⟩ ⟨m, .Tensor A B⟩
| tensor_right {m : M} [Allow (𝒪 m).tensor] (A B : Formula m) : SubFormula ⟨m, B⟩ ⟨m, .Tensor A B⟩
| plus_left    {m : M} [Allow (𝒪 m).plus]   (A B : Formula m) : SubFormula ⟨m, A⟩ ⟨m, .Plus A B⟩
| plus_right   {m : M} [Allow (𝒪 m).plus]   (A B : Formula m) : SubFormula ⟨m, B⟩ ⟨m, .Plus A B⟩
| with_left    {m : M} [Allow (𝒪 m).with_]  (A B : Formula m) : SubFormula ⟨m, A⟩ ⟨m, .With A B⟩
| with_right   {m : M} [Allow (𝒪 m).with_]  (A B : Formula m) : SubFormula ⟨m, B⟩ ⟨m, .With A B⟩
| up   {k m : M} [Allow (𝒪 m).up]   (h : k ≤ m) (A : Formula k) : SubFormula ⟨k, A⟩ ⟨m, .Up h A⟩
| down {m l : M} [Allow (𝒪 m).down] (h : m ≤ l) (A : Formula l) : SubFormula ⟨l, A⟩ ⟨m, .Down h A⟩

infix:50 " ≺ᶠ " => SubFormula

/-- Every formula is accessible under `SubFormula`. -/
lemma acc_subFormula {m : M} (φ : Formula m) :
  Acc (SubFormula (M := M)) ⟨m, φ⟩ := by
  induction φ <;>
  constructor <;>
  intro y h <;>
  cases h <;>
  assumption

/-- `SubFormula` is well-founded on `MFormula M`. -/
lemma wf_subFormula : WellFounded (SubFormula (M := M)) :=
  ⟨fun ⟨_, φ⟩ => acc_subFormula φ⟩

/-- Register `SubFormula` as the `WellFoundedRelation` for `MFormula M` (`termination_by`). -/
instance instWFSubFormula : WellFoundedRelation (MFormula M) where
  rel := SubFormula
  wf := wf_subFormula

@[simp]
def isAtomic {m : M} : Formula m → Prop
  | .Atom (atom := _) _ => True
  | _ => False

end Formula
