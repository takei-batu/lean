import MathProject.ProofTheory.Adjoint.Context

/-!
# Context Permutation (`Perm` / `~ᶜ`) and Automated Solver (`autoPerm`)

Defines permutation equivalence directly on `Context` (without `toList`),
derives common structural rearrangement lemmas, and provides `AutoPerm` / `autoPerm`
for automatic synthesis on both concrete contexts and abstract variable patterns.
-/

namespace Context

/-- Structural permutation equivalence on `Context`. -/
inductive Perm {α : Type} : Context α → Context α → Type where
  | refl (Γ : Context α) : Perm Γ Γ
  | symm {Γ₁ Γ₂ : Context α} : Perm Γ₁ Γ₂ → Perm Γ₂ Γ₁
  | trans {Γ₁ Γ₂ Γ₃ : Context α} : Perm Γ₁ Γ₂ → Perm Γ₂ Γ₃ → Perm Γ₁ Γ₃
  | empty_join {Γ : Context α} : Perm (.join .empty Γ) Γ
  | join_empty {Γ : Context α} : Perm (.join Γ .empty) Γ
  | join_comm {Γ₁ Γ₂ : Context α} : Perm (.join Γ₁ Γ₂) (.join Γ₂ Γ₁)
  | join_assoc {Γ₁ Γ₂ Γ₃ : Context α} :
      Perm (.join (.join Γ₁ Γ₂) Γ₃) (.join Γ₁ (.join Γ₂ Γ₃))
  | cons_join {x : α} {Γ : Context α} :
      Perm (.cons x Γ) (.join (.cons x .empty) Γ)
  | cons_cong {x : α} {Γ₁ Γ₂ : Context α} :
      Perm Γ₁ Γ₂ → Perm (.cons x Γ₁) (.cons x Γ₂)
  | join_cong {L₁ L₂ R₁ R₂ : Context α} :
      Perm L₁ L₂ → Perm R₁ R₂ → Perm (.join L₁ R₁) (.join L₂ R₂)

infix:50 " ~ᶜ " => Context.Perm

namespace Perm

/-- Swap the first two elements: `x ::ᶜ y ::ᶜ Γ ~ᶜ y ::ᶜ x ::ᶜ Γ`. -/
def cons_swap {α : Type} (x y : α) (Γ : Context α) :
    (x ::ᶜ y ::ᶜ Γ) ~ᶜ (y ::ᶜ x ::ᶜ Γ) :=
  (Perm.cons_join).trans <|
  (Perm.join_cong (Perm.refl ctx[x]) Perm.cons_join).trans <|
  (Perm.symm Perm.join_assoc).trans <|
  (Perm.join_cong Perm.join_comm (Perm.refl Γ)).trans <|
  (Perm.join_assoc).trans <|
  (Perm.join_cong (Perm.refl ctx[y]) (Perm.symm Perm.cons_join)).trans <|
  (Perm.symm Perm.cons_join)

/-- Move head `x` into the right branch of `Δ ++ᶜ Γ`. -/
def cons_move_right {α : Type} (x : α) (Δ Γ : Context α) :
    (x ::ᶜ (Δ ++ᶜ Γ)) ~ᶜ (Δ ++ᶜ (x ::ᶜ Γ)) :=
  (Perm.cons_join).trans <|
  (Perm.symm Perm.join_assoc).trans <|
  (Perm.join_cong Perm.join_comm (Perm.refl Γ)).trans <|
  (Perm.join_assoc).trans <|
  (Perm.join_cong (Perm.refl Δ) (Perm.symm Perm.cons_join))

/-- Pull head `x` out of the left branch `(x ::ᶜ Γ₁) ++ᶜ Γ₂`. -/
def cons_move_left {α : Type} (x : α) (Γ₁ Γ₂ : Context α) :
    ((x ::ᶜ Γ₁) ++ᶜ Γ₂) ~ᶜ (x ::ᶜ (Γ₁ ++ᶜ Γ₂)) :=
  (Perm.join_cong Perm.cons_join (Perm.refl Γ₂)).trans <|
  (Perm.join_assoc).trans <|
  (Perm.symm Perm.cons_join)

/-- Collapse an `IsEmpty` context to `.empty`. -/
def ofIsEmpty {α : Type} : {Γ : Context α} → IsEmpty Γ → Γ ~ᶜ .empty
  | _, .empty => Perm.refl .empty
  | _, .join hL hR =>
    (Perm.join_cong (ofIsEmpty hL) (ofIsEmpty hR)).trans Perm.empty_join

/-- Convert a single `Extract` witness into a head-normalized permutation. -/
def ofExtract {α : Type} : {x : α} → {Γ Γ' : Context α} →
    Extract x Γ Γ' → Γ ~ᶜ (x ::ᶜ Γ')
  | x, _, Γ, .head => Perm.refl (x ::ᶜ Γ)
  | x, _, _, .tail (y := y) ext =>
    (Perm.cons_cong (ofExtract ext)).trans (Perm.cons_swap y x _)
  | x, _, _, .left (Γ₂ := Γ₂) ext =>
    (Perm.join_cong (ofExtract ext) (Perm.refl Γ₂)).trans (Perm.cons_move_left x _ Γ₂)
  | x, _, _, .right (Γ₁ := Γ₁) ext =>
    (Perm.join_cong (Perm.refl Γ₁) (ofExtract ext)).trans (Perm.symm (Perm.cons_move_right x Γ₁ _))

/-- Swap the outer two prefixes: `A ++ᶜ (B ++ᶜ C) ~ᶜ B ++ᶜ (A ++ᶜ C)`. -/
def join_swap_left {α : Type} (A B C : Context α) :
    (A ++ᶜ (B ++ᶜ C)) ~ᶜ (B ++ᶜ (A ++ᶜ C)) :=
  (Perm.symm Perm.join_assoc).trans <|
  (Perm.join_cong Perm.join_comm (Perm.refl C)).trans <|
  Perm.join_assoc

/-- Swap the inner two contexts: `(A ++ᶜ B) ++ᶜ (C ++ᶜ D) ~ᶜ (A ++ᶜ C) ++ᶜ (B ++ᶜ D)`. -/
def join_swap_mid {α : Type} (A B C D : Context α) :
    ((A ++ᶜ B) ++ᶜ (C ++ᶜ D)) ~ᶜ ((A ++ᶜ C) ++ᶜ (B ++ᶜ D)) :=
  Perm.join_assoc.trans <|
  (Perm.join_cong (Perm.refl A) (join_swap_left B C D)).trans <|
  (Perm.symm Perm.join_assoc)

end Perm

-- =============================================================================
-- Automated Permutation Solver (`ExtractCtx` + `AutoPerm`)
-- =============================================================================

/-- Extract all elements of `Δ` sequentially from `Γ`, leaving `Γ'`. -/
class inductive ExtractCtx {α : Type} :
    Context α → Context α → outParam (Context α) → Type where
  | empty {Γ : Context α} : ExtractCtx .empty Γ Γ
  | cons {x : α} {Δ Γ Γ' Γ'' : Context α}
      (ext : Extract x Γ Γ') (rest : ExtractCtx Δ Γ' Γ'') :
      ExtractCtx (x ::ᶜ Δ) Γ Γ''
  | join {Δ₁ Δ₂ Γ Γ' Γ'' : Context α}
      (e₁ : ExtractCtx Δ₁ Γ Γ') (e₂ : ExtractCtx Δ₂ Γ' Γ'') :
      ExtractCtx (Δ₁ ++ᶜ Δ₂) Γ Γ''

instance instExtractCtxEmpty {α : Type} {Γ : Context α} :
    ExtractCtx .empty Γ Γ := ExtractCtx.empty

instance instExtractCtxCons {α : Type} {x : α} {Δ Γ Γ' Γ'' : Context α}
    [ext : Extract x Γ Γ'] [rest : ExtractCtx Δ Γ' Γ''] :
    ExtractCtx (x ::ᶜ Δ) Γ Γ'' := ExtractCtx.cons ext rest

instance instExtractCtxJoin {α : Type} {Δ₁ Δ₂ Γ Γ' Γ'' : Context α}
    [e₁ : ExtractCtx Δ₁ Γ Γ'] [e₂ : ExtractCtx Δ₂ Γ' Γ''] :
    ExtractCtx (Δ₁ ++ᶜ Δ₂) Γ Γ'' := ExtractCtx.join e₁ e₂

/-- Build a `Perm` witness from `ExtractCtx`. -/
def ExtractCtx.toPerm {α : Type} : {Δ Γ Γ' : Context α} →
    ExtractCtx Δ Γ Γ' → Γ ~ᶜ (Δ ++ᶜ Γ')
  | _, _, _, .empty => Perm.symm Perm.empty_join
  | _, _, _, .cons (x := x) ext rest =>
    (Perm.ofExtract ext).trans <|
    (Perm.cons_cong (ExtractCtx.toPerm rest)).trans <|
    (Perm.symm (Perm.cons_move_left x _ _))
  | _, _, _, .join e₁ e₂ =>
    (ExtractCtx.toPerm e₁).trans <|
    (Perm.join_cong (Perm.refl _) (ExtractCtx.toPerm e₂)).trans <|
    (Perm.symm Perm.join_assoc)

/-- Typeclass wrapper for terminating `Perm` synthesis. -/
class AutoPerm {α : Type} (Γ₁ Γ₂ : Context α) : Type where
  perm : Γ₁ ~ᶜ Γ₂

-- 1) Reflexivity (highest priority)
instance (priority := 10000) instAutoPermRefl {α : Type} {Γ : Context α} :
    AutoPerm Γ Γ where
  perm := Perm.refl Γ

-- 2) Non-recursive variable-pattern rules (no `AutoPerm` subgoals, cannot loop)
instance (priority := 5000) instAutoPermEmptyJoin {α : Type} {Γ : Context α} :
    AutoPerm (.empty ++ᶜ Γ) Γ where
  perm := Perm.empty_join

instance (priority := 5000) instAutoPermEmptyJoinRev {α : Type} {Γ : Context α} :
    AutoPerm Γ (.empty ++ᶜ Γ) where
  perm := Perm.symm Perm.empty_join

instance (priority := 5000) instAutoPermJoinEmpty {α : Type} {Γ : Context α} :
    AutoPerm (Γ ++ᶜ .empty) Γ where
  perm := Perm.join_empty

instance (priority := 5000) instAutoPermJoinEmptyRev {α : Type} {Γ : Context α} :
    AutoPerm Γ (Γ ++ᶜ .empty) where
  perm := Perm.symm Perm.join_empty

instance (priority := 5000) instAutoPermJoinComm {α : Type} {Γ₁ Γ₂ : Context α} :
    AutoPerm (Γ₁ ++ᶜ Γ₂) (Γ₂ ++ᶜ Γ₁) where
  perm := Perm.join_comm

instance (priority := 5000) instAutoPermJoinAssoc {α : Type} {Γ₁ Γ₂ Γ₃ : Context α} :
    AutoPerm ((Γ₁ ++ᶜ Γ₂) ++ᶜ Γ₃) (Γ₁ ++ᶜ (Γ₂ ++ᶜ Γ₃)) where
  perm := Perm.join_assoc

instance (priority := 5000) instAutoPermJoinAssocRev {α : Type} {Γ₁ Γ₂ Γ₃ : Context α} :
    AutoPerm (Γ₁ ++ᶜ (Γ₂ ++ᶜ Γ₃)) ((Γ₁ ++ᶜ Γ₂) ++ᶜ Γ₃) where
  perm := Perm.symm Perm.join_assoc

instance (priority := 5000) instAutoPermConsJoin {α : Type} {x : α} {Γ : Context α} :
    AutoPerm (x ::ᶜ Γ) (ctx[x] ++ᶜ Γ) where
  perm := Perm.cons_join

instance (priority := 5000) instAutoPermConsJoinRev {α : Type} {x : α} {Γ : Context α} :
    AutoPerm (ctx[x] ++ᶜ Γ) (x ::ᶜ Γ) where
  perm := Perm.symm Perm.cons_join

instance (priority := 5000) instAutoPermConsSwap {α : Type} {x y : α} {Γ : Context α} :
    AutoPerm (x ::ᶜ y ::ᶜ Γ) (y ::ᶜ x ::ᶜ Γ) where
  perm := Perm.cons_swap x y Γ

instance (priority := 5000) instAutoPermConsMoveRight {α : Type} {x : α} {Δ Γ : Context α} :
    AutoPerm (x ::ᶜ (Δ ++ᶜ Γ)) (Δ ++ᶜ (x ::ᶜ Γ)) where
  perm := Perm.cons_move_right x Δ Γ

instance (priority := 5000) instAutoPermConsMoveRightRev {α : Type} {x : α} {Δ Γ : Context α} :
    AutoPerm (Δ ++ᶜ (x ::ᶜ Γ)) (x ::ᶜ (Δ ++ᶜ Γ)) where
  perm := Perm.symm (Perm.cons_move_right x Δ Γ)

instance (priority := 5000) instAutoPermConsMoveLeft {α : Type} {x : α} {Γ₁ Γ₂ : Context α} :
    AutoPerm ((x ::ᶜ Γ₁) ++ᶜ Γ₂) (x ::ᶜ (Γ₁ ++ᶜ Γ₂)) where
  perm := Perm.cons_move_left x Γ₁ Γ₂

instance (priority := 5000) instAutoPermConsMoveLeftRev {α : Type} {x : α} {Γ₁ Γ₂ : Context α} :
    AutoPerm (x ::ᶜ (Γ₁ ++ᶜ Γ₂)) ((x ::ᶜ Γ₁) ++ᶜ Γ₂) where
  perm := Perm.symm (Perm.cons_move_left x Γ₁ Γ₂)

instance (priority := 5000) instAutoPermJoinSwapLeft {α : Type} {A B C : Context α} :
    AutoPerm (A ++ᶜ (B ++ᶜ C)) (B ++ᶜ (A ++ᶜ C)) where
  perm := Perm.join_swap_left A B C

instance (priority := 5000) instAutoPermJoinSwapMid {α : Type} {A B C D : Context α} :
    AutoPerm ((A ++ᶜ B) ++ᶜ (C ++ᶜ D)) ((A ++ᶜ C) ++ᶜ (B ++ᶜ D)) where
  perm := Perm.join_swap_mid A B C D

-- 3) Structural congruence (strictly shrinks both arguments)
instance instAutoPermConsCong {α : Type} {x : α} {Γ₁ Γ₂ : Context α}
    [h : AutoPerm Γ₁ Γ₂] :
    AutoPerm (x ::ᶜ Γ₁) (x ::ᶜ Γ₂) where
  perm := Perm.cons_cong h.perm

instance instAutoPermJoinCong {α : Type} {L₁ L₂ R₁ R₂ : Context α}
    [hL : AutoPerm L₁ L₂] [hR : AutoPerm R₁ R₂] :
    AutoPerm (L₁ ++ᶜ R₁) (L₂ ++ᶜ R₂) where
  perm := Perm.join_cong hL.perm hR.perm

-- 4) Concrete extraction fallback (`ExtractCtx` + `IsEmpty`)
instance (priority := low) instAutoPermExtract {α : Type} {Γ₁ Γ₂ rem : Context α}
    [ex : ExtractCtx Γ₁ Γ₂ rem] [hEmpty : IsEmpty rem] :
    AutoPerm Γ₁ Γ₂ where
  perm :=
    let p₁ : Γ₂ ~ᶜ (Γ₁ ++ᶜ rem) := ExtractCtx.toPerm ex
    let p₂ : (Γ₁ ++ᶜ rem) ~ᶜ Γ₁ :=
      (Perm.join_cong (Perm.refl Γ₁) (Perm.ofIsEmpty hEmpty)).trans Perm.join_empty
    Perm.symm (p₁.trans p₂)

/-- Automatically synthesize a `Perm` (`~ᶜ`) proof. -/
def autoPerm {α : Type} {Γ₁ Γ₂ : Context α} [ap : AutoPerm Γ₁ Γ₂] : Γ₁ ~ᶜ Γ₂ :=
  ap.perm

end Context

-- =============================================================================
-- Examples & Smoke Tests
-- =============================================================================

section Test

open Context

private abbrev pA : Context Nat := cons_n 1 9 ctx[9, 7]

-- Explicit `Perm` constructors & combinators
#check (Perm.join_comm : (ctx[1, 2] ++ᶜ ctx[3, 4]) ~ᶜ (ctx[3, 4] ++ᶜ ctx[1, 2]))
#check (Perm.cons_swap 1 2 ctx[3] : ctx[1, 2, 3] ~ᶜ ctx[2, 1, 3])
#check (Perm.cons_move_right 9 ctx[1, 2] ctx[3] :
  (9 ::ᶜ (ctx[1, 2] ++ᶜ ctx[3])) ~ᶜ (ctx[1, 2] ++ᶜ (9 ::ᶜ ctx[3])))

private def permEx : ctx[1, 2, 3] ~ᶜ ctx[3, 2, 1] :=
  (Perm.cons_swap 1 2 ctx[3]).trans <|
  (Perm.cons_cong (Perm.cons_swap 1 3 ctx[])).trans <|
  (Perm.cons_swap 2 3 ctx[1])

#check permEx

-- `autoPerm` on concrete contexts
#check (autoPerm : ctx[1, 2, 3] ~ᶜ ctx[3, 2, 1])
#check (autoPerm : (ctx[1, 2] ++ᶜ ctx[3]) ~ᶜ ctx[3, 1, 2])
#check (autoPerm : (9 ::ᶜ (ctx[1, 2] ++ᶜ ctx[3])) ~ᶜ (ctx[1, 2] ++ᶜ (9 ::ᶜ ctx[3])))
#check (autoPerm : pA ~ᶜ ctx[9, 9, 7])
#check (autoPerm : ctx[9, 9, 7] ~ᶜ pA)

-- `autoPerm` on abstract variable patterns
example {α : Type} (x : α) (Δ Γ : Context α) :
    (x ::ᶜ (Δ ++ᶜ Γ)) ~ᶜ (Δ ++ᶜ (x ::ᶜ Γ)) := autoPerm
example {α : Type} (Δ Γ : Context α) :
    (Δ ++ᶜ Γ) ~ᶜ (Γ ++ᶜ Δ) := autoPerm
example {α : Type} (x : α) (A Δ Γ : Context α) :
    (A ++ᶜ (x ::ᶜ (Δ ++ᶜ Γ))) ~ᶜ (A ++ᶜ (Δ ++ᶜ (x ::ᶜ Γ))) := autoPerm
example {α : Type} (A B C D : Context α) :
    ((A ++ᶜ B) ++ᶜ (C ++ᶜ D)) ~ᶜ ((A ++ᶜ C) ++ᶜ (B ++ᶜ D)) := autoPerm

end Test
