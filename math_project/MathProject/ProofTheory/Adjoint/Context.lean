import MathProject.ProofTheory.Adjoint.Formula

/-!
# Binary Tree + List Context (`Context`)

A hybrid context structure combining list-like assumption sequences (`cons`) with
explicit boundary-preserving joins (`join`):
- `empty`: empty context
- `cons x Γ` (`x ::ᶜ Γ`): prepend a formula (list-like, avoids `.empty` clutter)
- `join Γ₁ Γ₂` (`Γ₁ ++ᶜ Γ₂`): boundary-preserving join (e.g., for `cons_n`)
- `ctx[a, b, ...]`: macro expanding directly to nested `Context.cons`
-/

/-- Context with both linear `cons` and boundary-preserving `join`. -/
inductive Context (α : Type) where
  | empty : Context α
  | cons  : α → Context α → Context α
  | join  : Context α → Context α → Context α
  deriving Repr, DecidableEq

/-- Macro expanding `ctx[a, b, ...]` directly into `Context.cons` constructors. -/
syntax "ctx[" term,* "]" : term
macro_rules
  | `(ctx[]) => `(Context.empty)
  | `(ctx[$x]) => `(Context.cons $x Context.empty)
  | `(ctx[$x, $xs,*]) => `(Context.cons $x ctx[$xs,*])

/-- Infix notations matching `List.cons` (`67`) and `List.append` (`65`). -/
infixr:67 " ::ᶜ " => Context.cons
infixr:65 " ++ᶜ " => Context.join

namespace Context

/-- Number of elements in the context. -/
@[simp]
def count {α : Type} : Context α → Nat
  | .empty => 0
  | .cons _ Γ => count Γ + 1
  | .join Γ₁ Γ₂ => count Γ₁ + count Γ₂

/-- Convert a `List` to a `Context`. -/
@[reducible, simp]
def ofList {α : Type} : List α → Context α
  | [] => .empty
  | x :: xs => .cons x (ofList xs)

/-- Coerce a `List α` to `Context α` via `ofList`. -/
instance {α : Type} : Coe (List α) (Context α) where
  coe := ofList

/-- Flatten a `Context` to a `List` (utility only). -/
def toList {α : Type} : Context α → List α
  | .empty => []
  | .cons x Γ => x :: toList Γ
  | .join Γ₁ Γ₂ => toList Γ₁ ++ toList Γ₂

/-- `n` copies of `x` built with `cons`. -/
@[reducible, simp]
def rep {α : Type} (n : Nat) (x : α) : Context α :=
  match n with
  | 0 => .empty
  | n + 1 => .cons x (rep n x)

/-- `rep n x ++ᶜ Γ`: keeps an explicit `.join` boundary between `x^n` and `Γ`. -/
@[reducible, simp]
def cons_n {α : Type} (n : Nat) (x : α) (Γ : Context α) : Context α :=
  .join (rep n x) Γ

/-- Witness that every element in the context equals `x`. -/
inductive AllEq {α : Type} (x : α) : Context α → Type where
  | empty : AllEq x .empty
  | cons  {Γ : Context α} : AllEq x Γ → AllEq x (.cons x Γ)
  | join  {Γ₁ Γ₂ : Context α} : AllEq x Γ₁ → AllEq x Γ₂ → AllEq x (.join Γ₁ Γ₂)

/-- `rep n x` satisfies `AllEq x`. -/
def allEq_rep {α : Type} (n : Nat) (x : α) : AllEq x (rep n x) :=
  match n with
  | 0 => .empty
  | n + 1 => .cons (allEq_rep n x)

-- =============================================================================
-- 1. Declaration of Independence (`DoI`)
-- =============================================================================

/-- `Γ ≥ᶜ k`: every formula in `Γ` has mode `≥ k`. -/
@[simp]
def DoI {M : Type} [Preorder M] [HasOperator M] (Γ : Context (MFormula M)) (k : M) : Prop :=
  match Γ with
  | .empty => True
  | .cons x Γ' => x.1 ≥ k ∧ DoI Γ' k
  | .join Γ₁ Γ₂ => DoI Γ₁ k ∧ DoI Γ₂ k

infix:50 " ≥ᶜ " => Context.DoI

-- =============================================================================
-- 2. Single-Element Extraction (`Extract`)
-- =============================================================================

/-- Extract one occurrence of `x` from `Γ`, leaving remainder `Γ'`. -/
class inductive Extract {α : Type} (x : α) :
    Context α → outParam (Context α) → Type where
  | head {Γ : Context α} : Extract x (.cons x Γ) Γ
  | tail {y : α} {Γ Γ' : Context α} (ext : Extract x Γ Γ') :
      Extract x (.cons y Γ) (.cons y Γ')
  | left {Γ₁ Γ₁' Γ₂ : Context α} (ext : Extract x Γ₁ Γ₁') :
      Extract x (.join Γ₁ Γ₂) (.join Γ₁' Γ₂)
  | right {Γ₁ Γ₂ Γ₂' : Context α} (ext : Extract x Γ₂ Γ₂') :
      Extract x (.join Γ₁ Γ₂) (.join Γ₁ Γ₂')

instance (priority := high) instExtractHead {α : Type} {x : α} {Γ : Context α} :
    Extract x (.cons x Γ) Γ := Extract.head

instance instExtractTail {α : Type} {x y : α} {Γ Γ' : Context α}
    [ext : Extract x Γ Γ'] :
    Extract x (.cons y Γ) (.cons y Γ') := Extract.tail ext

instance instExtractLeft {α : Type} {x : α} {Γ₁ Γ₁' Γ₂ : Context α}
    [ext : Extract x Γ₁ Γ₁'] :
    Extract x (.join Γ₁ Γ₂) (.join Γ₁' Γ₂) := Extract.left ext

instance instExtractRight {α : Type} {x : α} {Γ₁ Γ₂ Γ₂' : Context α}
    [ext : Extract x Γ₂ Γ₂'] :
    Extract x (.join Γ₁ Γ₂) (.join Γ₁ Γ₂') := Extract.right ext

/-- Extracting from `AllEq φ Δ` yields `x = φ` and preserves `AllEq φ` on the remainder. -/
def allEq_extract {α : Type} {φ : α} : {x : α} → {Δ Δ' : Context α} →
    AllEq φ Δ → Extract x Δ Δ' → PProd (x = φ) (AllEq φ Δ')
  | _, _, _, .cons h, .head => ⟨rfl, h⟩
  | _, _, _, .cons h, .tail ext =>
    let ⟨hx, h'⟩ := allEq_extract h ext
    ⟨hx, .cons h'⟩
  | _, _, _, .join h₁ h₂, .left ext =>
    let ⟨hx, h₁'⟩ := allEq_extract h₁ ext
    ⟨hx, .join h₁' h₂⟩
  | _, _, _, .join h₁ h₂, .right ext =>
    let ⟨hx, h₂'⟩ := allEq_extract h₂ ext
    ⟨hx, .join h₁ h₂'⟩

-- =============================================================================
-- 3. Context Splitting (`Split`)
-- =============================================================================

/-- Partition `Γ` into `L` and `R` while preserving `.join` boundaries. -/
inductive Split {α : Type} : Context α → Context α → Context α → Type where
  | empty : Split .empty .empty .empty
  | cons_left {x : α} {L R Γ : Context α} (sp : Split L R Γ) :
      Split (.cons x L) R (.cons x Γ)
  | cons_right {x : α} {L R Γ : Context α} (sp : Split L R Γ) :
      Split L (.cons x R) (.cons x Γ)
  | join {L₁ R₁ Γ₁ L₂ R₂ Γ₂ : Context α} :
      Split L₁ R₁ Γ₁ → Split L₂ R₂ Γ₂ →
      Split (.join L₁ L₂) (.join R₁ R₂) (.join Γ₁ Γ₂)

/-- Splitting `AllEq φ Δ` preserves `AllEq φ` on both halves. -/
def allEq_split {α : Type} {φ : α} : {L R Δ : Context α} →
    AllEq φ Δ → Split L R Δ → AllEq φ L × AllEq φ R
  | _, _, _, .empty, .empty => ⟨.empty, .empty⟩
  | _, _, _, .cons h, .cons_left sp =>
    let ⟨hL, hR⟩ := allEq_split h sp
    ⟨.cons hL, hR⟩
  | _, _, _, .cons h, .cons_right sp =>
    let ⟨hL, hR⟩ := allEq_split h sp
    ⟨hL, .cons hR⟩
  | _, _, _, .join h₁ h₂, .join sp₁ sp₂ =>
    let ⟨hL₁, hR₁⟩ := allEq_split h₁ sp₁
    let ⟨hL₂, hR₂⟩ := allEq_split h₂ sp₂
    ⟨.join hL₁ hL₂, .join hR₁ hR₂⟩

-- =============================================================================
-- 4. Emptiness / Singleton Predicates (`IsEmpty` / `IsOne`)
-- =============================================================================

/-- Typeclass witness that `Γ` contains only `.empty` and `.join`. -/
class inductive IsEmpty {α : Type} : Context α → Type where
  | empty : IsEmpty .empty
  | join  {L R : Context α} (hL : IsEmpty L) (hR : IsEmpty R) : IsEmpty (.join L R)

instance instIsEmptyEmpty {α : Type} : IsEmpty (.empty : Context α) :=
  IsEmpty.empty

instance instIsEmptyJoin {α : Type} {L R : Context α} [hL : IsEmpty L] [hR : IsEmpty R] :
    IsEmpty (.join L R) :=
  IsEmpty.join hL hR

/-- Typeclass witness that `Γ` contains `x` once and is otherwise empty. -/
class inductive IsOne {α : Type} (x : α) : Context α → Type where
  | head  {Γ : Context α} (h : IsEmpty Γ) : IsOne x (.cons x Γ)
  | left  {L R : Context α} (hL : IsOne x L) (hR : IsEmpty R) : IsOne x (.join L R)
  | right {L R : Context α} (hL : IsEmpty L) (hR : IsOne x R) : IsOne x (.join L R)

instance instIsOneHead {α : Type} {x : α} {Γ : Context α} [h : IsEmpty Γ] :
    IsOne x (.cons x Γ) :=
  IsOne.head h

instance instIsOneLeft {α : Type} {x : α} {L R : Context α} [hL : IsOne x L] [hR : IsEmpty R] :
    IsOne x (.join L R) :=
  IsOne.left hL hR

instance instIsOneRight {α : Type} {x : α} {L R : Context α} [hL : IsEmpty L] [hR : IsOne x R] :
    IsOne x (.join L R) :=
  IsOne.right hL hR

end Context

-- =============================================================================
-- 5. Examples & Smoke Tests
-- =============================================================================

section Test

open Context

-- Macro `ctx[...]` and notations `::ᶜ` / `++ᶜ`
#check (ctx[1, 2, 3] : Context Nat)
#eval ctx[1, 2, 3]
#check (1 ::ᶜ 2 ::ᶜ ctx[] ++ᶜ ctx[3, 4] : Context Nat)
#eval (1 ::ᶜ 2 ::ᶜ ctx[] ++ᶜ ctx[3, 4]) == (ctx[1, 2] ++ᶜ ctx[3, 4])
-- true

-- Boundary preservation under `cons_n`
private abbrev cA : Context Nat := cons_n 1 9 ctx[9, 7]
private abbrev cB : Context Nat := cons_n 2 9 ctx[7]

#eval cA
#eval cB
#eval cA == cB
-- false

-- Typeclass resolution for `Extract` and `IsOne`
#check (inferInstance : Extract 9 cA _)
#check (inferInstance : Extract 7 cA _)
#check (inferInstance : IsOne 9 ctx[9])

-- Coercion `List α → Context α` tests
#check ([1, 2, 3] : Context Nat)
#eval ([1, 2, 3] : Context Nat)
#eval ([1, 2, 3] : Context Nat) == ctx[1, 2, 3]
#check (([1, 2] : Context Nat) ++ᶜ [3, 4])
#eval (([1, 2] : Context Nat) ++ᶜ [3, 4])

example : IsEmpty (([] : List Nat) : Context Nat) := inferInstance
example : IsOne 9 ([9] : Context Nat) := inferInstance
example : Extract 7 ([9, 7] : Context Nat) ctx[9] := inferInstance

end Test
