/-!
# List Permutation (`PermList` / `~ᵖ`) and Minimal Solver (`AutoPerm`)

Constructive (`Type`-valued) permutation over `List`, mirroring `List.Perm`
with minimal constructors (`nil`, `cons`, `swap`, `trans`) and `AutoPerm`.
-/

/-- Constructive permutation on `List`. -/
inductive PermList {α : Type} : List α → List α → Type where
| nil : PermList [] []
| cons (x : α) {l₁ l₂ : List α} : PermList l₁ l₂ → PermList (x :: l₁) (x :: l₂)
| swap (x y : α) (l : List α) : PermList (y :: x :: l) (x :: y :: l)
| trans {l₁ l₂ l₃ : List α} : PermList l₁ l₂ → PermList l₂ l₃ → PermList l₁ l₃

infix:50 " ~ᵖ " => PermList

namespace PermList

def refl {α : Type} : (l : List α) → l ~ᵖ l
| [] => .nil
| x :: xs => .cons x (refl xs)

def symm {α : Type} : {l₁ l₂ : List α} → (l₁ ~ᵖ l₂) → (l₂ ~ᵖ l₁)
| _, _, .nil => .nil
| _, _, .cons x p => .cons x (symm p)
| _, _, .swap x y l => .swap y x l
| _, _, .trans p₁ p₂ => .trans (symm p₂) (symm p₁)

theorem mem_iff {α : Type} {a : α} : {l₁ l₂ : List α} → (l₁ ~ᵖ l₂) → (a ∈ l₁ ↔ a ∈ l₂)
| _, _, .nil => Iff.rfl
| _, _, .cons _ p => by simp only [List.mem_cons, mem_iff p]
| _, _, .swap _ _ _ => by simp only [List.mem_cons]; exact or_left_comm
| _, _, .trans p₁ p₂ => (mem_iff p₁).trans (mem_iff p₂)

/-- Index of the `i`-th element of `l₁` after applying permutation `p : l₁ ~ᵖ l₂`. -/
@[simp]
def track {α : Type} {l₁ l₂ : List α} : (l₁ ~ᵖ l₂) → Nat → Nat
| .nil, i => i
| .cons _ _, 0 => 0
| .cons _ p, i + 1 => p.track i + 1
| .swap _ _ _, 0 => 1
| .swap _ _ _, 1 => 0
| .swap _ _ _, i + 2 => i + 2
| .trans p₁ p₂, i => p₂.track (p₁.track i)

end PermList

/-- Single-element extraction on `List` (used by `AutoPerm`). -/
class inductive Extract {α : Type} (x : α) : List α → outParam (List α) → Type where
| head {xs : List α} : Extract x (x :: xs) xs
| tail {y : α} {xs ys : List α} (ext : Extract x xs ys) : Extract x (y :: xs) (y :: ys)

instance (priority := high) instExtractHead {α : Type} {x : α} {xs : List α} :
  Extract x (x :: xs) xs := Extract.head

instance instExtractTail {α : Type} {x y : α} {xs ys : List α} [ext : Extract x xs ys] :
  Extract x (y :: xs) (y :: ys) := Extract.tail ext

def PermList.ofExtract {α : Type} : {x : α} → {l l' : List α} → Extract x l l' → (l ~ᵖ x :: l')
| x, _, xs, .head => PermList.refl (x :: xs)
| x, _, _, .tail (y := y) ext => (PermList.cons y (ofExtract ext)).trans (PermList.swap x y _)

/-- Sequential sublist extraction on `List` (handles `::` and `++` for `AutoPerm`). -/
class inductive ExtractList {α : Type} : List α → List α → outParam (List α) → Type where
| nil {l : List α} : ExtractList [] l l
| cons {x : α} {xs l l' l'' : List α} (ext : Extract x l l') (rest : ExtractList xs l' l'') :
  ExtractList (x :: xs) l l''

@[instance_reducible]
def ExtractList.append {α : Type} :
  {l₁ l₂ l l' l'' : List α} → ExtractList l₁ l l' → ExtractList l₂ l' l'' → ExtractList (l₁ ++ l₂) l l''
| _, _, _, _, _, .nil, e₂ => e₂
| _, _, _, _, _, .cons ext rest, e₂ => .cons ext (rest.append e₂)

def ExtractList.toPerm {α : Type} : {Δ l : List α} → ExtractList Δ l [] → (Δ ~ᵖ l)
| _, _, .nil => .nil
| _, _, .cons ext rest => (PermList.cons _ (toPerm rest)).trans (PermList.symm (PermList.ofExtract ext))

instance instExtractListNil {α : Type} {l : List α} :
  ExtractList [] l l := ExtractList.nil

instance instExtractListCons {α : Type} {x : α} {xs l l' l'' : List α}
  [ext : Extract x l l'] [rest : ExtractList xs l' l''] :
  ExtractList (x :: xs) l l'' := ExtractList.cons ext rest

instance instExtractListAppend {α : Type} {l₁ l₂ l l' l'' : List α}
  [e₁ : ExtractList l₁ l l'] [e₂ : ExtractList l₂ l' l''] :
  ExtractList (l₁ ++ l₂) l l'' := e₁.append e₂

/-- Typeclass wrapper for automatic `PermList` synthesis. -/
class AutoPerm {α : Type} (l₁ l₂ : List α) : Type where
  perm : l₁ ~ᵖ l₂

instance (priority := 10000) instAutoPermRefl {α : Type} {l : List α} :
  AutoPerm l l where
  perm := PermList.refl l

instance (priority := 5000) instAutoPermSwap {α : Type} {x y : α} {l : List α} :
  AutoPerm (y :: x :: l) (x :: y :: l) where
  perm := PermList.swap x y l

instance (priority := low) instAutoPermExtract {α : Type} {l₁ l₂ : List α}
  [ex : ExtractList l₁ l₂ []] : AutoPerm l₁ l₂ where
  perm := ExtractList.toPerm ex

def autoPerm {α : Type} {l₁ l₂ : List α} [ap : AutoPerm l₁ l₂] : l₁ ~ᵖ l₂ :=
  ap.perm

section Test

#check (autoPerm : [1, 2, 3] ~ᵖ [1, 2, 3])
#check (autoPerm : [1, 2, 3] ~ᵖ [2, 1, 3])
#check (autoPerm : [1, 2, 3] ~ᵖ [3, 1, 2])
#check (autoPerm : ([3, 4] ++ [1, 2]) ~ᵖ [1, 2, 3, 4])

end Test
