import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Finset.Lattice.Basic
import MathProject.ProofTheory.Adjoint.DoI

/-! -/

namespace ADJI

open Formula
open scoped Multiset

variable {M : Type} [Preorder M] [HasOperator M] [HasSigma M]

/- Mathlib provides `Std.Commutative` / `Std.Associative` on `Finset` for `(· ∪ ·)` and `(· ⊓ ·)`,
but not for `(· ∩ ·)`, so we register them locally for `Multiset.fold`. -/
private instance : Std.Commutative (α := Finset StLabel) (· ∩ ·) := ⟨Finset.inter_comm⟩
private instance : Std.Associative (α := Finset StLabel) (· ∩ ·) := ⟨Finset.inter_assoc⟩

def sigma_antecedent (Γ : Multiset (MFormula M)) : Finset StLabel :=
  (Γ.map (fun ⟨m, _⟩ => σ m)).fold (· ∩ ·) {𝖶, 𝖢}

notation "σ[" Γ "]" => sigma_antecedent Γ

@[simp]
lemma sigma_antecedent_zero : sigma_antecedent (M := M) 0 = {𝖶, 𝖢} := rfl

@[simp]
lemma sigma_antecedent_singleton (𝒜 : MFormula M) : sigma_antecedent {𝒜} = σ 𝒜.mode := by
  ext s
  simp only [sigma_antecedent, Multiset.map_singleton, Multiset.fold_singleton,
    Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  cases s
  · simp only [reduceCtorEq, or_false, and_true]
  · simp only [reduceCtorEq, or_true, and_true]

@[simp]
lemma sigma_antecedent_add (Γ₁ Γ₂ : Multiset (MFormula M)) :
  sigma_antecedent (Γ₁ + Γ₂) = (sigma_antecedent Γ₁) ∩ (sigma_antecedent Γ₂) := by
  ext s
  simp only [sigma_antecedent, Multiset.map_add, ← Multiset.fold_add, Finset.inter_self]

@[simp]
lemma sigma_antecedent_cons (𝒜 : MFormula M) (Γ : Multiset (MFormula M)) :
  sigma_antecedent (𝒜 ::ₘ Γ) = σ 𝒜.mode ∩ sigma_antecedent Γ := by
  rw [← Multiset.singleton_add, sigma_antecedent_add, sigma_antecedent_singleton]

lemma mem_sigma_antecedent_zero (s : StLabel) :
  s ∈ sigma_antecedent (M := M) 0 := by
  rw [sigma_antecedent_zero]
  cases s <;> simp

/- Keep or Discard: `(𝒜)^α, Γ` -/
def KorD (𝒜 : MFormula M) (α : Bool) (Γ : Multiset (MFormula M)) : Multiset (MFormula M) :=
  match α with
  | true => 𝒜 ::ₘ Γ
  | false => Γ

@[simp] lemma KorD_true (𝒜 : MFormula M) (Γ : Multiset (MFormula M)) :
    KorD 𝒜 true Γ = 𝒜 ::ₘ Γ := rfl

@[simp] lemma KorD_false (𝒜 : MFormula M) (Γ : Multiset (MFormula M)) :
    KorD 𝒜 false Γ = Γ := rfl

-- scoped notation:67 𝒜:68 "^[" α "]" " ::ₘ " Γ:67 => KorD 𝒜 α Γ

lemma multiset_add_left_comm {α : Type*} (s t u : Multiset α) :
    s + (t + u) = t + (s + u) := by
  rw [← Multiset.add_assoc, Multiset.add_comm s t, Multiset.add_assoc]

/-- Automatically discharge multiset context equalities (`hΓ`) up to order, `::ₘ`, `{...}`, `0`, and `KorD`. -/
macro "multiset_ac" : tactic =>
  `(tactic| first
    | rfl
    | simp only [KorD_true, KorD_false,
        Multiset.insert_eq_cons, ← Multiset.singleton_add,
        Multiset.add_zero, Multiset.zero_add,
        Multiset.add_assoc, Multiset.add_comm, multiset_add_left_comm])

/-- Automatically discharge DoI / mode order side conditions (`side`). -/
macro "DoI_ac" : tactic =>
  `(tactic| simp [*])

/-- Automatically discharge structural side conditions (`hW`, `hC`, `hα`, `hβ`). -/
macro "side_ac" : tactic =>
  `(tactic| simp [*])

/- If α or β are 1, then C ∈ σ(m) should be treated as an additional premise of the rule. -/
@[simp]
def Cont (α : Bool) (m : M) : Prop :=
  match α with
  | true => 𝖢 ∈ σ m
  | false => True

inductive Derivation :
Multiset (MFormula M) → MFormula M → Type where
/- Identity -/
| Identity {𝒜 : MFormula M} {Γ : Multiset (MFormula M)}
  (Γ' : Multiset (MFormula M) := 0)
  (hW : 𝖶 ∈ σ[Γ'] := by side_ac)
  (hΓ : Γ = 𝒜 ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒜
/- Plus and Zero -/
| Plus_L {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟₁ : Derivation (⟨m, A⟩ ::ₘ KorD ⟨m, A.Plus B⟩ α Γ') 𝒞)
  (𝒟₂ : Derivation (⟨m, B⟩ ::ₘ KorD ⟨m, A.Plus B⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, A.Plus B⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| Plus_R_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : Derivation Γ ⟨m, A⟩) : Derivation Γ ⟨m, A.Plus B⟩
| Plus_R_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : Derivation Γ ⟨m, B⟩) : Derivation Γ ⟨m, A.Plus B⟩
| Zero_L {m : M} [zero : Allow (𝒪 m).zero] {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)}
  (hΓ : Γ = ⟨m, Zero⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
-- no Zero_R
/- With and Top -/
| With_L_1 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (⟨m, A⟩ ::ₘ KorD ⟨m, A.With B⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, A.With B⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| With_L_2 {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (⟨m, B⟩ ::ₘ KorD ⟨m, A.With B⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, A.With B⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| With_R {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟₁ : Derivation Γ ⟨m, A⟩) (𝒟₂ : Derivation Γ ⟨m, B⟩) :
  Derivation Γ ⟨m, A.With B⟩
-- no Top_L
| Top_R {m : M} [top : Allow (𝒪 m).top] {Γ : Multiset (MFormula M)} :
  Derivation Γ ⟨m, Top⟩
/- Tensor and One -/
| Tensor_L {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ KorD ⟨m, A.Tensor B⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, A.Tensor B⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| Tensor_R {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Γ : Multiset (MFormula M)} (Φ₁ Φ₂ Φ₃ : Multiset (MFormula M))
  (𝒟₁ : Derivation (Φ₁ + Φ₂) ⟨m, A⟩) (𝒟₂ : Derivation (Φ₂ + Φ₃) ⟨m, B⟩)
  (hC : 𝖢 ∈ σ[Φ₂] := by side_ac)
  (hΓ : Γ = Φ₁ + Φ₂ + Φ₃ := by multiset_ac) :
  Derivation Γ ⟨m, A.Tensor B⟩
| One_L {m : M} [one : Allow (𝒪 m).one] {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (KorD ⟨m, One⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, One⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| One_R {m : M} [one : Allow (𝒪 m).one] {Γ : Multiset (MFormula M)}
  (hW : 𝖶 ∈ σ[Γ] := by side_ac) : Derivation Γ ⟨m, One⟩
/- Imp -/
| Imp_L {m : M} [imp : Allow (𝒪 m).imp] (A B : Formula m) {𝒞 : MFormula M}
  {Γ : Multiset (MFormula M)} (α β : Bool) (Φ₁ Φ₂ Φ₃ : Multiset (MFormula M))
  (𝒟₁ : Derivation (KorD ⟨m, A.Imp B⟩ α (Φ₁ + Φ₂)) ⟨m, A⟩)
  (𝒟₂ : Derivation (⟨m, B⟩ ::ₘ KorD ⟨m, A.Imp B⟩ β (Φ₂ + Φ₃)) 𝒞)
  (side : Φ₁ + Φ₂ ≥ₘ m := by DoI_ac)
  (hC : 𝖢 ∈ σ[Φ₂] := by side_ac)
  (hα : Cont α m := by side_ac)
  (hβ : Cont β m := by side_ac)
  (hΓ : Γ = ⟨m, A.Imp B⟩ ::ₘ (Φ₁ + Φ₂ + Φ₃) := by multiset_ac) :
  Derivation Γ 𝒞
| Imp_R {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m} {Γ : Multiset (MFormula M)}
  (𝒟 : Derivation (⟨m, A⟩ ::ₘ Γ) ⟨m, B⟩) : Derivation Γ ⟨m, A.Imp B⟩
/- Shift -/
| Down_L {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (⟨l, A⟩ ::ₘ KorD ⟨m, Down h A⟩ α Γ') 𝒞)
  (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, Down h A⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| Down_R {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  {Γ : Multiset (MFormula M)} (Φ₁ Φ₂ : Multiset (MFormula M))
  (𝒟 : Derivation Φ₁ ⟨l, A⟩)
  (side : Φ₁ ≥ₘ l := by DoI_ac) (hW : 𝖶 ∈ σ[Φ₂] := by side_ac)
  (hΓ : Γ = Φ₁ + Φ₂ := by multiset_ac) :
  Derivation Γ ⟨m, Down h A⟩
| Up_L {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l} {𝒞 : MFormula M}
  {Γ Γ' : Multiset (MFormula M)} (α : Bool)
  (𝒟 : Derivation (⟨l, A⟩ ::ₘ KorD ⟨m, Up h A⟩ α Γ') 𝒞)
  (side : l ≥ 𝒞.mode := by DoI_ac) (hα : Cont α m := by side_ac)
  (hΓ : Γ = ⟨m, Up h A⟩ ::ₘ Γ' := by multiset_ac) :
  Derivation Γ 𝒞
| Up_R {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  {Γ : Multiset (MFormula M)}
  (𝒟 : Derivation Γ ⟨l, A⟩) : Derivation Γ ⟨m, Up h A⟩

infix:45 " ⇒ᴵ " => Derivation
scoped infix:45 " ⇒ " => Derivation

/-- Provability in cut-free ADJI (`Γ ⊢ 𝒞`): existence of a cut-free derivation `Γ ⇒ 𝒞`
satisfying Declaration of Independence (`Γ ≥ₘ 𝒞.mode`). -/
def Provable (Γ : Multiset (MFormula M)) (𝒞 : MFormula M) : Prop :=
  ∃ _ : Γ ⇒ 𝒞, Γ ≥ₘ 𝒞.mode

infix:45 " ⊢ᴵ " => Provable
scoped infix:45 " ⊢ " => Provable

end ADJI
