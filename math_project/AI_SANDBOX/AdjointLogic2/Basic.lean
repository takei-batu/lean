import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Adjoint logic: modes and syntax

This file formalizes the basic setup of adjoint logic (Chapter 2 of the thesis excerpt):

* a *mode structure*: a preorder of modes `M` together with a monotone map
  `σ : M → Set StructRule` saying which structural rules (weakening `W`, contraction `C`)
  each mode admits;
* the multiplicities `μ m` of a mode (used by multicut);
* propositions `Prp m`, *intrinsically indexed by their mode* `m`. Shifts carry the proof
  of the mode inequality they require (`↑ᵐₖ` needs `k ≤ m`, `↓ˡₘ` needs `m ≤ l`).
  External/internal choice `&`, `⊕` are binary, together with their units `⊤` and `0`;
* contexts `Ctx M`: multisets of hypotheses `⟨m, A⟩` where `A : Prp m`;
* the relation `Ψ ≥ₘ k` (every hypothesis in `Ψ` has mode `≥ k`) used to state the
  *declaration of independence*;
* the set `σ(Ψ)` of structural properties shared by all hypotheses of a context
  (Definition 1).
-/

universe u

namespace AdjointLogic

/-- The structural rules that a mode may admit: weakening and contraction. -/
inductive StructRule
  | W
  | C
  deriving DecidableEq, Repr

/-- A mode structure for adjoint logic: a preorder of modes and a monotone assignment
`σ` of admissible structural rules to each mode. Following the thesis, `k ≤ m` means
that a proof of a proposition at mode `k` may depend on hypotheses at mode `m`. -/
class AdjointModes (M : Type u) extends Preorder M where
  /-- The structural rules admitted at a mode. -/
  σ : M → Set StructRule
  /-- `σ` is monotone: higher modes admit at least the structural rules of lower ones. -/
  σ_mono : ∀ {m k : M}, m ≤ k → σ m ⊆ σ k

export AdjointModes (σ σ_mono)

section Modes

variable {M : Type u} [AdjointModes M]

/-- The multiplicities of a mode: how many copies of a proposition of mode `m`
may be removed by a single multicut.
`μ(m) = {n | (n = 0 ∧ W ∈ σ(m)) ∨ n = 1 ∨ (n ≥ 2 ∧ C ∈ σ(m))}`. -/
def μ (m : M) : Set ℕ :=
  {n | (n = 0 ∧ StructRule.W ∈ σ m) ∨ n = 1 ∨ (2 ≤ n ∧ StructRule.C ∈ σ m)}

theorem one_mem_μ (m : M) : 1 ∈ μ m := Or.inr (Or.inl rfl)

theorem zero_mem_μ {m : M} (h : StructRule.W ∈ σ m) : 0 ∈ μ m := Or.inl ⟨rfl, h⟩

theorem mem_μ_of_contr {m : M} (h : StructRule.C ∈ σ m) {n : ℕ} (hn : 1 ≤ n) : n ∈ μ m := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨h2, h⟩)

end Modes

/-! ### Propositions -/

/-- Propositions of adjoint logic, indexed by their mode.

`Aₘ, Bₘ ::= pₘ | Aₘ ⊸ Bₘ | Aₘ ⊗ Bₘ | 1ₘ | Aₘ ⊕ Bₘ | 0ₘ | Aₘ & Bₘ | ⊤ₘ | ↑ᵐₖ Aₖ | ↓ˡₘ Aₗ`

(the choices of the thesis are represented by their binary and nullary instances). -/
inductive Prp {M : Type u} [LE M] : M → Type u
  /-- atomic proposition `pₘ` -/
  | atom {m : M} (n : ℕ) : Prp m
  /-- linear implication `Aₘ ⊸ Bₘ` -/
  | lolli {m : M} (A B : Prp m) : Prp m
  /-- multiplicative conjunction `Aₘ ⊗ Bₘ` -/
  | tensor {m : M} (A B : Prp m) : Prp m
  /-- multiplicative unit `1ₘ` -/
  | one {m : M} : Prp m
  /-- internal choice `Aₘ ⊕ Bₘ` -/
  | plus {m : M} (A B : Prp m) : Prp m
  /-- additive falsity `0ₘ`, the unit of `⊕` -/
  | zero {m : M} : Prp m
  /-- external choice `Aₘ & Bₘ` -/
  | amp {m : M} (A B : Prp m) : Prp m
  /-- additive truth `⊤ₘ`, the unit of `&` -/
  | top {m : M} : Prp m
  /-- upshift `↑ᵐₖ Aₖ`, requiring `k ≤ m` -/
  | up {k m : M} (h : k ≤ m) (A : Prp k) : Prp m
  /-- downshift `↓ˡₘ Aₗ`, requiring `m ≤ l` -/
  | down {m l : M} (h : m ≤ l) (A : Prp l) : Prp m

@[inherit_doc] scoped infixr:25 " ⊸ " => Prp.lolli
@[inherit_doc] scoped infixr:35 " ⊗ " => Prp.tensor
@[inherit_doc] scoped infixr:30 " ⊕ₐ " => Prp.plus
@[inherit_doc] scoped infixr:30 " &ₐ " => Prp.amp
@[inherit_doc] scoped notation "𝟏" => Prp.one
@[inherit_doc] scoped notation "𝟎" => Prp.zero
@[inherit_doc] scoped notation "⊤ₐ" => Prp.top

/-! ### Contexts -/

/-- A hypothesis: a proposition together with its mode. -/
abbrev Hyp (M : Type u) [LE M] := Σ m : M, Prp m

/-- Contexts are multisets of hypotheses (exchange is built in). -/
abbrev Ctx (M : Type u) [LE M] := Multiset (Hyp M)

section Ctx

variable {M : Type u} [AdjointModes M]

/-- `Ψ ≥ₘ k`: every hypothesis `Bₘ` in `Ψ` satisfies `m ≥ k`. -/
def Ctx.AtLeast (Ψ : Ctx M) (k : M) : Prop := ∀ h ∈ Ψ, k ≤ h.1

@[inherit_doc] scoped infix:50 " ≥ₘ " => Ctx.AtLeast

namespace Ctx

@[simp] theorem atLeast_zero (k : M) : (0 : Ctx M) ≥ₘ k := by
  simp [AtLeast]

@[simp] theorem atLeast_cons {a : Hyp M} {Ψ : Ctx M} {k : M} :
    (a ::ₘ Ψ) ≥ₘ k ↔ k ≤ a.1 ∧ Ψ ≥ₘ k := by
  simp [AtLeast]

@[simp] theorem atLeast_singleton {a : Hyp M} {k : M} :
    ({a} : Ctx M) ≥ₘ k ↔ k ≤ a.1 := by
  simp [AtLeast]

@[simp] theorem atLeast_add {Ψ₁ Ψ₂ : Ctx M} {k : M} :
    (Ψ₁ + Ψ₂) ≥ₘ k ↔ Ψ₁ ≥ₘ k ∧ Ψ₂ ≥ₘ k := by
  simp only [AtLeast, Multiset.mem_add]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

@[simp] theorem atLeast_replicate {n : ℕ} {a : Hyp M} {k : M} :
    (Multiset.replicate n a) ≥ₘ k ↔ n = 0 ∨ k ≤ a.1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Multiset.replicate_succ, ih]; tauto

/-- `≥ₘ` is downward closed in the mode. -/
theorem AtLeast.trans {Ψ : Ctx M} {k m : M} (h : Ψ ≥ₘ m) (hkm : k ≤ m) : Ψ ≥ₘ k :=
  fun x hx => le_trans hkm (h x hx)

theorem AtLeast.mono {Ψ Ψ' : Ctx M} {k : M} (h : Ψ ≥ₘ k) (hle : Ψ' ≤ Ψ) : Ψ' ≥ₘ k :=
  fun x hx => h x (Multiset.mem_of_le hle hx)

/-- `σ(Ψ)`: the structural properties shared by all hypotheses of `Ψ` (Definition 1).
We define it directly as an intersection; the inductive clauses of the thesis are the
lemmas `sigma_zero`, `sigma_singleton`, `sigma_add`. -/
def sigma (Ψ : Ctx M) : Set StructRule := {s | ∀ h ∈ Ψ, s ∈ σ h.1}

@[simp] theorem sigma_zero : sigma (0 : Ctx M) = Set.univ := by
  ext s; simp [sigma]

@[simp] theorem sigma_singleton (a : Hyp M) : sigma ({a} : Ctx M) = σ a.1 := by
  ext s; simp [sigma]

@[simp] theorem sigma_cons (a : Hyp M) (Ψ : Ctx M) : sigma (a ::ₘ Ψ) = σ a.1 ∩ sigma Ψ := by
  ext s; simp [sigma]

@[simp] theorem sigma_add (Ψ₁ Ψ₂ : Ctx M) : sigma (Ψ₁ + Ψ₂) = sigma Ψ₁ ∩ sigma Ψ₂ := by
  ext s
  simp only [sigma, Multiset.mem_add, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- If `Ψ ≥ₘ m` then, by monotonicity of `σ`, every structural rule of `m` is shared by
all hypotheses of `Ψ`. -/
theorem AtLeast.sigma_subset {Ψ : Ctx M} {m : M} (h : Ψ ≥ₘ m) : σ m ⊆ sigma Ψ :=
  fun _ hs x hx => σ_mono (h x hx) hs

end Ctx

end Ctx

/-- Tactic proving equalities of contexts up to reordering. -/
macro "ctx_eq" : tactic =>
  `(tactic| ((try simp only [← Multiset.singleton_add, add_zero, zero_add, Multiset.replicate_succ,
      Multiset.replicate_zero]); try abel))

end AdjointLogic
