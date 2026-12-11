import AI_SANDBOX.AdjointLogic2.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# A total order on hypotheses, and sorting contexts

A context is a multiset, so in general its hypotheses cannot be listed computably: the list
would depend on the representative. If the hypotheses are totally ordered, the *sorted* list
does not depend on the representative, and it can be computed (`Ctx.toSortedList`).

Atomic propositions are natural numbers, which are already totally ordered. A hypothesis also
contains modes, so we assume a total order on modes (`ModeOrder M`). This order is only used
for sorting. It is unrelated to the preorder `k ≤ m` of `AdjointModes M`, and it is therefore
not registered as an order on `M` itself.

The order on hypotheses is obtained by encoding a proposition injectively as the list of its
nodes in prefix order (`Prp.code`), compared lexicographically.
-/

universe u

namespace AdjointLogic

/-- A total order on modes, used only for sorting contexts. -/
class ModeOrder (M : Type u) where
  /-- The total order. It need not be related to the preorder of modes. -/
  order : LinearOrder M

/-- A copy of `M` carrying the total order of `ModeOrder M` (and not the preorder of modes). -/
def ModeKey (M : Type u) : Type u := M

instance {M : Type u} [ModeOrder M] : LinearOrder (ModeKey M) := ModeOrder.order (M := M)

/-- Modes with a total order have decidable equality. -/
@[reducible] def ModeOrder.decidableEq (M : Type u) [ModeOrder M] : DecidableEq M :=
  inferInstanceAs (DecidableEq (ModeKey M))

/-- A total order on modes given by an injective numbering. -/
@[reducible] def ModeOrder.ofInjective {M : Type u} (f : M → ℕ) (hf : Function.Injective f) :
    ModeOrder M :=
  ⟨LinearOrder.lift' f hf⟩

/-- A node of a proposition: its mode, its connective, and its index if it is an atom. -/
abbrev Node (M : Type u) := ModeKey M ×ₗ ℕ ×ₗ ℕ

/-- The node of mode `m` with connective number `t` and atom index `n`. -/
def node {M : Type u} (m : M) (t n : ℕ) : Node M := toLex (m, toLex (t, n))

theorem node_inj {M : Type u} {m m' : M} {t t' n n' : ℕ} :
    node m t n = node m' t' n' ↔ m = m' ∧ t = t' ∧ n = n' := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (toLex.injective h)
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj (toLex.injective h₂)
    exact ⟨h₁, h₃, h₄⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

section Code

variable {M : Type u} [LE M]

/-- The nodes of a proposition in prefix order. -/
def Prp.code : {m : M} → Prp m → List (Node M)
  | m, .atom n => [node m 0 n]
  | m, .lolli A B => node m 1 0 :: (A.code ++ B.code)
  | m, .tensor A B => node m 2 0 :: (A.code ++ B.code)
  | m, .one => [node m 3 0]
  | m, .plus A B => node m 4 0 :: (A.code ++ B.code)
  | m, .zero => [node m 5 0]
  | m, .amp A B => node m 6 0 :: (A.code ++ B.code)
  | m, .top => [node m 7 0]
  | m, .up _ A => node m 8 0 :: A.code
  | m, .down _ A => node m 9 0 :: A.code

/-- `Prp.code` is a prefix code: a proposition can be read back from the front of a list. -/
theorem Prp.code_append_inj {m : M} (A : Prp m) : ∀ {m' : M} (B : Prp m') {r s : List (Node M)},
    A.code ++ r = B.code ++ s → (⟨m, A⟩ : Hyp M) = ⟨m', B⟩ ∧ r = s := by
  induction A with
  | atom n | one | zero | top =>
    intro m' B r s h
    cases B <;> simp only [code, List.cons_append, List.nil_append, List.cons.injEq, node_inj] at h
    all_goals first
      | (obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨⟨rfl, -, -⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (exfalso; omega)
  | lolli A₁ A₂ ih₁ ih₂ | tensor A₁ A₂ ih₁ ih₂ | plus A₁ A₂ ih₁ ih₂ | amp A₁ A₂ ih₁ ih₂ =>
    intro m' B r s h
    cases B <;> simp only [code, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, node_inj] at h
    all_goals first
      | (obtain ⟨⟨rfl, -, -⟩, h⟩ := h
         obtain ⟨e₁, h⟩ := ih₁ _ h
         obtain ⟨e₂, rfl⟩ := ih₂ _ h
         cases e₁; cases e₂; exact ⟨rfl, rfl⟩)
      | (exfalso; omega)
  | up _ A ih | down _ A ih =>
    intro m' B r s h
    cases B <;> simp only [code, List.cons_append, List.nil_append,
      List.cons.injEq, node_inj] at h
    all_goals first
      | (obtain ⟨⟨rfl, -, -⟩, h⟩ := h
         obtain ⟨e, rfl⟩ := ih _ h
         cases e; exact ⟨rfl, rfl⟩)
      | (exfalso; omega)

/-- The encoding of a hypothesis. -/
def Hyp.code (a : Hyp M) : List (Node M) := a.2.code

theorem Hyp.code_injective : Function.Injective (Hyp.code (M := M)) := fun a b h =>
  (Prp.code_append_inj a.2 b.2 (r := []) (s := []) (by simpa [Hyp.code] using h)).1

variable [ModeOrder M]

/-- The total order on hypotheses. -/
def Hyp.Le (a b : Hyp M) : Prop := Hyp.code a ≤ Hyp.code b

instance : DecidableRel (Hyp.Le (M := M)) := fun a b =>
  inferInstanceAs (Decidable (Hyp.code a ≤ Hyp.code b))

instance : IsTrans (Hyp M) Hyp.Le := ⟨fun _ _ _ h₁ h₂ => le_trans (α := List (Node M)) h₁ h₂⟩

instance : Std.Antisymm (Hyp.Le (M := M)) :=
  ⟨fun _ _ h₁ h₂ => Hyp.code_injective (le_antisymm h₁ h₂)⟩

instance : Std.Total (Hyp.Le (M := M)) := ⟨fun a b => le_total (Hyp.code a) (Hyp.code b)⟩

end Code

namespace Ctx

variable {M : Type u} [AdjointModes M] [ModeOrder M]

/-- The sorted list of the hypotheses of a context. -/
def toSortedList (Ψ : Ctx M) : List (Hyp M) := Multiset.sort Ψ Hyp.Le

@[simp] theorem coe_toSortedList (Ψ : Ctx M) : (Ψ.toSortedList : Ctx M) = Ψ :=
  Multiset.sort_eq _ _

@[simp] theorem mem_toSortedList {Ψ : Ctx M} {a : Hyp M} : a ∈ Ψ.toSortedList ↔ a ∈ Ψ :=
  Multiset.mem_sort _

end Ctx

end AdjointLogic
