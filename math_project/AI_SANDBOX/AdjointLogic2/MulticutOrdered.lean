import AI_SANDBOX.AdjointLogic2.HypOrder
import AI_SANDBOX.AdjointLogic2.MulticutComputable

/-!
# Cut elimination as a program, with ordered contexts

A variant of `AdjointLogic.MulticutComputable`. There, the list of the hypotheses of `Ψ₁`
needed to weaken or contract the whole context `Ψ₁` is read off a derivation, and the rules
`0L` and `⊤R` have to carry such a list. Here we assume a total order on modes
(`[ModeOrder M]`), which gives a total order on hypotheses. The list is then computed from the
context itself by sorting (`Ctx.toSortedList`). Consequently:

* `DerivO` has *exactly* the rules of `Deriv`, with no list argument in `0L` and `⊤R`;
* `cutE` and the auxiliary functions do not pass lists around;
* decidable equality of modes follows from the total order;
* when a context is weakened or contracted, the rules are applied in an order that depends
  only on the context, and not on the derivation.

The main definitions are `Ordered.multicut` and `Ordered.cutElim`. The proof is otherwise the
same as in `AdjointLogic.MulticutComputable`, from which we reuse the splitting of contexts
(`consEqRepAdd`, `addEqRepAdd`).
-/

universe u

namespace AdjointLogic

namespace Ordered

open Computable (consEqRepAdd addEqRepAdd)

variable {M : Type u} [AdjointModes M]

local notation "rep" => Multiset.replicate

/-! ### Proof-relevant derivations -/

/-- Derivations of ADJᴱ (Figure 2.1) as data. The rules are exactly those of `Deriv`. -/
inductive DerivO (cutOK idOK : Bool) : Ctx M → (k : M) → Prp k → Type u
  /-- identity at an atomic proposition -/
  | idAtom {m : M} (n : ℕ) : DerivO cutOK idOK {⟨m, .atom n⟩} m (.atom n)
  /-- identity `Aₘ ⊢ Aₘ` -/
  | id (hi : idOK = true) {m : M} (A : Prp m) : DerivO cutOK idOK {⟨m, A⟩} m A
  /-- `Ψ₁ ≥ m ≥ k,  Ψ₁ ⊢ Aₘ,  Ψ₂, Aₘ ⊢ Cₖ  ⟹  Ψ₁, Ψ₂ ⊢ Cₖ` -/
  | cut (hc : cutOK = true) {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}
      (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) :
      DerivO cutOK idOK Ψ₁ m A → DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ₂) k C →
      DerivO cutOK idOK (Ψ₁ + Ψ₂) k C
  /-- `W ∈ σ(m),  Ψ ⊢ Cₖ  ⟹  Ψ, Aₘ ⊢ Cₖ` -/
  | weaken {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} (hW : StructRule.W ∈ σ m) :
      DerivO cutOK idOK Ψ k C → DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  /-- `C ∈ σ(m),  Ψ, Aₘ, Aₘ ⊢ Cₖ  ⟹  Ψ, Aₘ ⊢ Cₖ` -/
  | contract {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} (hC : StructRule.C ∈ σ m) :
      DerivO cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ Ψ) k C → DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  /-- `⊕R₁` -/
  | plusR₁ {Ψ : Ctx M} {m : M} {A B : Prp m} :
      DerivO cutOK idOK Ψ m A → DerivO cutOK idOK Ψ m (A ⊕ₐ B)
  /-- `⊕R₂` -/
  | plusR₂ {Ψ : Ctx M} {m : M} {A B : Prp m} :
      DerivO cutOK idOK Ψ m B → DerivO cutOK idOK Ψ m (A ⊕ₐ B)
  /-- `⊕L` -/
  | plusL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → DerivO cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C →
      DerivO cutOK idOK (⟨m, A ⊕ₐ B⟩ ::ₘ Ψ) k C
  /-- `0L`: `Ψ, 0ₘ ⊢ Cₖ` (no premises) -/
  | zeroL {Ψ : Ctx M} {m k : M} {C : Prp k} :
      DerivO cutOK idOK (⟨m, 𝟎⟩ ::ₘ Ψ) k C
  /-- `&R` -/
  | ampR {Ψ : Ctx M} {m : M} {A B : Prp m} :
      DerivO cutOK idOK Ψ m A → DerivO cutOK idOK Ψ m B → DerivO cutOK idOK Ψ m (A &ₐ B)
  /-- `&L₁` -/
  | ampL₁ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → DerivO cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  /-- `&L₂` -/
  | ampL₂ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      DerivO cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C → DerivO cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  /-- `⊤R`: `Ψ ⊢ ⊤ₘ` (no premises) -/
  | topR {Ψ : Ctx M} {m : M} : DerivO cutOK idOK Ψ m ⊤ₐ
  /-- `⊗R` -/
  | tensorR {Ψ₁ Ψ₂ : Ctx M} {m : M} {A B : Prp m} :
      DerivO cutOK idOK Ψ₁ m A → DerivO cutOK idOK Ψ₂ m B →
      DerivO cutOK idOK (Ψ₁ + Ψ₂) m (A ⊗ B)
  /-- `⊗L` -/
  | tensorL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      DerivO cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Ψ) k C →
      DerivO cutOK idOK (⟨m, A ⊗ B⟩ ::ₘ Ψ) k C
  /-- `⊸R` -/
  | lolliR {Ψ : Ctx M} {m : M} {A B : Prp m} :
      DerivO cutOK idOK (⟨m, A⟩ ::ₘ Ψ) m B → DerivO cutOK idOK Ψ m (A ⊸ B)
  /-- `Ψ₁ ≥ m,  Ψ₁ ⊢ Aₘ,  Ψ₂, Bₘ ⊢ Cₖ  ⟹  Ψ₁, Ψ₂, Aₘ ⊸ Bₘ ⊢ Cₖ` -/
  | lolliL {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (h : Ψ₁ ≥ₘ m) :
      DerivO cutOK idOK Ψ₁ m A → DerivO cutOK idOK (⟨m, B⟩ ::ₘ Ψ₂) k C →
      DerivO cutOK idOK (⟨m, A ⊸ B⟩ ::ₘ (Ψ₁ + Ψ₂)) k C
  /-- `· ⊢ 1ₘ` -/
  | oneR {m : M} : DerivO cutOK idOK 0 m 𝟏
  /-- `1L` -/
  | oneL {Ψ : Ctx M} {m k : M} {C : Prp k} :
      DerivO cutOK idOK Ψ k C → DerivO cutOK idOK (⟨m, 𝟏⟩ ::ₘ Ψ) k C
  /-- `Ψ ≥ l,  Ψ ⊢ Aₗ  ⟹  Ψ ⊢ ↓ˡₘ Aₗ` -/
  | downR {Ψ : Ctx M} {m l : M} {hml : m ≤ l} {A : Prp l} (h : Ψ ≥ₘ l) :
      DerivO cutOK idOK Ψ l A → DerivO cutOK idOK Ψ m (.down hml A)
  /-- `Ψ, Aₗ ⊢ Cₖ  ⟹  Ψ, ↓ˡₘ Aₗ ⊢ Cₖ` -/
  | downL {Ψ : Ctx M} {m l k : M} {hml : m ≤ l} {A : Prp l} {C : Prp k} :
      DerivO cutOK idOK (⟨l, A⟩ ::ₘ Ψ) k C → DerivO cutOK idOK (⟨m, .down hml A⟩ ::ₘ Ψ) k C
  /-- `Ψ ⊢ Aₖ  ⟹  Ψ ⊢ ↑ᵐₖ Aₖ` -/
  | upR {Ψ : Ctx M} {k m : M} {hkm : k ≤ m} {A : Prp k} :
      DerivO cutOK idOK Ψ k A → DerivO cutOK idOK Ψ m (.up hkm A)
  /-- `k ≥ l,  Ψ, Aₖ ⊢ Cₗ  ⟹  Ψ, ↑ᵐₖ Aₖ ⊢ Cₗ` -/
  | upL {Ψ : Ctx M} {k m l : M} {hkm : k ≤ m} {A : Prp k} {C : Prp l} (h : l ≤ k) :
      DerivO cutOK idOK (⟨k, A⟩ ::ₘ Ψ) l C → DerivO cutOK idOK (⟨m, .up hkm A⟩ ::ₘ Ψ) l C

/-- `Ψ ⊢ᴼ C`: derivations of ADJᴱ (with cut). -/
scoped notation:26 Ψ:27 " ⊢ᴼ " C:27 => DerivO true true Ψ _ C
/-- `Ψ ⊩ᴼ C`: cut-free derivations of ADJᴱ. -/
scoped notation:26 Ψ:27 " ⊩ᴼ " C:27 => DerivO false true Ψ _ C

namespace DerivO

variable {c i : Bool} {Ψ Ψ' : Ctx M} {k : M} {C : Prp k}

/-- Transport a derivation along an equality of contexts (e.g. a reordering). -/
def cast (h : Ψ = Ψ') (d : DerivO c i Ψ k C) : DerivO c i Ψ' k C := h ▸ d

/-- Forgetting the derivation tree. -/
theorem toDeriv (d : DerivO c i Ψ k C) : Deriv c i Ψ k C := by
  induction d with
  | idAtom n => exact .idAtom n
  | id hi A => exact .id hi A
  | cut hc h₁ h₂ _ _ ih₁ ih₂ => exact .cut hc h₁ h₂ ih₁ ih₂
  | weaken hW _ ih => exact .weaken hW ih
  | contract hC _ ih => exact .contract hC ih
  | plusR₁ _ ih => exact .plusR₁ ih
  | plusR₂ _ ih => exact .plusR₂ ih
  | plusL _ _ ih₁ ih₂ => exact .plusL ih₁ ih₂
  | zeroL => exact .zeroL
  | ampR _ _ ih₁ ih₂ => exact .ampR ih₁ ih₂
  | ampL₁ _ ih => exact .ampL₁ ih
  | ampL₂ _ ih => exact .ampL₂ ih
  | topR => exact .topR
  | tensorR _ _ ih₁ ih₂ => exact .tensorR ih₁ ih₂
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL h _ _ ih₁ ih₂ => exact .lolliL h ih₁ ih₂
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | downR h _ ih => exact .downR h ih
  | downL _ ih => exact .downL ih
  | upR _ ih => exact .upR ih
  | upL h _ ih => exact .upL h ih

/-- Every derivable sequent has a derivation tree. -/
theorem nonempty_of_deriv (d : Deriv c i Ψ k C) : Nonempty (DerivO c i Ψ k C) := by
  induction d with
  | idAtom n => exact ⟨.idAtom n⟩
  | id hi A => exact ⟨.id hi A⟩
  | cut hc h₁ h₂ _ _ ih₁ ih₂ => exact ⟨.cut hc h₁ h₂ ih₁.some ih₂.some⟩
  | weaken hW _ ih => exact ⟨.weaken hW ih.some⟩
  | contract hC _ ih => exact ⟨.contract hC ih.some⟩
  | plusR₁ _ ih => exact ⟨.plusR₁ ih.some⟩
  | plusR₂ _ ih => exact ⟨.plusR₂ ih.some⟩
  | plusL _ _ ih₁ ih₂ => exact ⟨.plusL ih₁.some ih₂.some⟩
  | zeroL => exact ⟨.zeroL⟩
  | ampR _ _ ih₁ ih₂ => exact ⟨.ampR ih₁.some ih₂.some⟩
  | ampL₁ _ ih => exact ⟨.ampL₁ ih.some⟩
  | ampL₂ _ ih => exact ⟨.ampL₂ ih.some⟩
  | topR => exact ⟨.topR⟩
  | tensorR _ _ ih₁ ih₂ => exact ⟨.tensorR ih₁.some ih₂.some⟩
  | tensorL _ ih => exact ⟨.tensorL ih.some⟩
  | lolliR _ ih => exact ⟨.lolliR ih.some⟩
  | lolliL h _ _ ih₁ ih₂ => exact ⟨.lolliL h ih₁.some ih₂.some⟩
  | oneR => exact ⟨.oneR⟩
  | oneL _ ih => exact ⟨.oneL ih.some⟩
  | downR h _ ih => exact ⟨.downR h ih.some⟩
  | downL _ ih => exact ⟨.downL ih.some⟩
  | upR _ ih => exact ⟨.upR ih.some⟩
  | upL h _ ih => exact ⟨.upL h ih.some⟩

/-- Number of rules in a derivation. -/
def size : {Ψ : Ctx M} → {k : M} → {C : Prp k} → DerivO c i Ψ k C → ℕ
  | _, _, _, .idAtom _ => 1
  | _, _, _, .id _ _ => 1
  | _, _, _, .cut _ _ _ d e => d.size + e.size + 1
  | _, _, _, .weaken _ d => d.size + 1
  | _, _, _, .contract _ d => d.size + 1
  | _, _, _, .plusR₁ d => d.size + 1
  | _, _, _, .plusR₂ d => d.size + 1
  | _, _, _, .plusL d e => d.size + e.size + 1
  | _, _, _, .zeroL => 1
  | _, _, _, .ampR d e => d.size + e.size + 1
  | _, _, _, .ampL₁ d => d.size + 1
  | _, _, _, .ampL₂ d => d.size + 1
  | _, _, _, .topR => 1
  | _, _, _, .tensorR d e => d.size + e.size + 1
  | _, _, _, .tensorL d => d.size + 1
  | _, _, _, .lolliR d => d.size + 1
  | _, _, _, .lolliL _ d e => d.size + e.size + 1
  | _, _, _, .oneR => 1
  | _, _, _, .oneL d => d.size + 1
  | _, _, _, .downR _ d => d.size + 1
  | _, _, _, .downL d => d.size + 1
  | _, _, _, .upR d => d.size + 1
  | _, _, _, .upL _ d => d.size + 1

/-- Number of cuts in a derivation. -/
def cuts : {Ψ : Ctx M} → {k : M} → {C : Prp k} → DerivO c i Ψ k C → ℕ
  | _, _, _, .idAtom _ => 0
  | _, _, _, .id _ _ => 0
  | _, _, _, .cut _ _ _ d e => d.cuts + e.cuts + 1
  | _, _, _, .weaken _ d => d.cuts
  | _, _, _, .contract _ d => d.cuts
  | _, _, _, .plusR₁ d => d.cuts
  | _, _, _, .plusR₂ d => d.cuts
  | _, _, _, .plusL d e => d.cuts + e.cuts
  | _, _, _, .zeroL => 0
  | _, _, _, .ampR d e => d.cuts + e.cuts
  | _, _, _, .ampL₁ d => d.cuts
  | _, _, _, .ampL₂ d => d.cuts
  | _, _, _, .topR => 0
  | _, _, _, .tensorR d e => d.cuts + e.cuts
  | _, _, _, .tensorL d => d.cuts
  | _, _, _, .lolliR d => d.cuts
  | _, _, _, .lolliL _ d e => d.cuts + e.cuts
  | _, _, _, .oneR => 0
  | _, _, _, .oneL d => d.cuts
  | _, _, _, .downR _ d => d.cuts
  | _, _, _, .downL d => d.cuts
  | _, _, _, .upR d => d.cuts
  | _, _, _, .upL _ d => d.cuts

end DerivO

/-! ### Structural rules on several hypotheses -/

namespace DerivO

variable {c i : Bool} {k : M} {C : Prp k}

/-- Weakening with every hypothesis of a list. -/
def weakenList : (l : List (Hyp M)) → (∀ h ∈ l, StructRule.W ∈ σ h.1) →
    {Ψ : Ctx M} → DerivO c i Ψ k C → DerivO c i ((l : Ctx M) + Ψ) k C
  | [], _, _, d => d.cast (by simp)
  | a :: l, hW, _, d =>
    (DerivO.weaken (A := a.2) (hW a (by simp))
      (weakenList l (fun h hh => hW h (by simp [hh])) d)).cast
      (by rw [← Multiset.cons_coe, Multiset.cons_add])

/-- Contracting a duplicated list of hypotheses. -/
def contractList : (l : List (Hyp M)) → (∀ h ∈ l, StructRule.C ∈ σ h.1) →
    {Ψ : Ctx M} → DerivO c i ((l : Ctx M) + (l : Ctx M) + Ψ) k C →
      DerivO c i ((l : Ctx M) + Ψ) k C
  | [], _, _, d => d.cast (by simp)
  | a :: l, hC, Ψ, d =>
    have d₁ : DerivO c i (⟨a.1, a.2⟩ ::ₘ ⟨a.1, a.2⟩ ::ₘ ((l : Ctx M) + (l : Ctx M) + Ψ)) k C :=
      d.cast (by simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons])
    have d₂ := (DerivO.contract (hC a (by simp)) d₁).cast
      (Ψ' := (l : Ctx M) + (l : Ctx M) + (a ::ₘ Ψ)) (by simp only [Multiset.add_cons])
    (contractList l (fun h hh => hC h (by simp [hh])) d₂).cast
      (by simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons])

/-- Weakening a whole context `Δ` with `W ∈ σ(Δ)`, in sorted order. -/
def weakenCtx [ModeOrder M] {Δ Ψ : Ctx M} (hW : StructRule.W ∈ Δ.sigma)
    (d : DerivO c i Ψ k C) : DerivO c i (Δ + Ψ) k C :=
  (weakenList Δ.toSortedList (fun h hh => hW h (Ctx.mem_toSortedList.mp hh)) d).cast (by simp)

/-- Contracting a whole duplicated context `Δ, Δ` into `Δ`, when `C ∈ σ(Δ)`, in sorted order. -/
def contractCtx [ModeOrder M] {Δ Ψ : Ctx M} (hC : StructRule.C ∈ Δ.sigma)
    (d : DerivO c i (Δ + Δ + Ψ) k C) : DerivO c i (Δ + Ψ) k C :=
  (contractList Δ.toSortedList (fun h hh => hC h (Ctx.mem_toSortedList.mp hh))
    (d.cast (by rw [Ctx.coe_toSortedList]))).cast (by rw [Ctx.coe_toSortedList])

/-- Contracting `n + 1` copies of a hypothesis into one. -/
def contractRep {m : M} {A : Prp m} (hC : StructRule.C ∈ σ m) :
    {n : ℕ} → {Ψ : Ctx M} →
      DerivO c i (rep (n + 1) ⟨m, A⟩ + Ψ) k C → DerivO c i (⟨m, A⟩ ::ₘ Ψ) k C
  | 0, _, d => d.cast (by simp)
  | n + 1, Ψ, d =>
    have d' : DerivO c i (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ (rep n ⟨m, A⟩ + Ψ)) k C :=
      d.cast (by simp [Multiset.replicate_succ])
    contractRep hC (n := n) ((DerivO.contract hC d').cast (by simp [Multiset.replicate_succ]))

end DerivO

/-! ### Copies of `Ψ₁` produced by the induction hypothesis -/

section Absorb

variable [ModeOrder M] {Ψ₁ X : Ctx M} {m k : M} {C : Prp k}

/-- Removing an extra copy of `Ψ₁` by contraction. -/
def absorb {i : ℕ} (hΨ₁ : Ψ₁ ≥ₘ m) (hi : i = 0 ∨ StructRule.C ∈ σ m)
    (d : Ψ₁ + (cp Ψ₁ i + X) ⊩ᴼ C) : Ψ₁ + X ⊩ᴼ C :=
  if h0 : i = 0 then d.cast (by simp [h0])
  else
    DerivO.contractCtx (hΨ₁.sigma_subset (hi.resolve_left h0))
      (d.cast (by rw [cp_pos Ψ₁ (Nat.pos_of_ne_zero h0)]; ctx_eq))

/-- Merging the copies of `Ψ₁` produced by two premises (commuting binary cases). -/
def combine2 {i j : ℕ} (hΨ₁ : Ψ₁ ≥ₘ m) (hpos : 0 < i + j) (hμ : i + j ∈ μ m)
    (d : cp Ψ₁ i + cp Ψ₁ j + X ⊩ᴼ C) : Ψ₁ + X ⊩ᴼ C :=
  if hi : i = 0 then
    d.cast (by rw [hi, cp_zero, cp_pos Ψ₁ (by omega), zero_add])
  else
    absorb (i := j) hΨ₁ (zero_or_C hμ (by omega))
      (d.cast (by rw [cp_pos Ψ₁ (Nat.pos_of_ne_zero hi)]; ctx_eq))

/-- Merging the copies of `Ψ₁` in the principal case of `⊸`. -/
def absorb2 {i j : ℕ} {Δ₁ Δ₂ : Ctx M} (hΨ₁ : Ψ₁ ≥ₘ m)
    (hμ : i + j + 1 ∈ μ m) (d : Ψ₁ + (cp Ψ₁ i + Δ₁ + (cp Ψ₁ j + Δ₂)) ⊩ᴼ C) :
    Ψ₁ + (Δ₁ + Δ₂) ⊩ᴼ C :=
  have d₁ := absorb (i := i) (X := Δ₁ + (cp Ψ₁ j + Δ₂)) hΨ₁ (zero_or_C hμ (by omega))
    (d.cast (by ctx_eq))
  absorb (i := j) hΨ₁ (zero_or_C hμ (by omega)) (d₁.cast (by ctx_eq))

end Absorb

/-- A multicut with `n` copies at an identity `𝒟 = (Aₘ ⊢ Aₘ)`. -/
def idCut {Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {n : ℕ} (hμ : n ∈ μ m)
    (E : rep n ⟨m, A⟩ + Ψ₂ ⊩ᴼ C) : ⟨m, A⟩ ::ₘ Ψ₂ ⊩ᴼ C :=
  match n, hμ, E with
  | 0, hμ, E => .weaken (W_of_zero_mem_μ hμ) (E.cast (by simp))
  | 1, _, E => E.cast (by ctx_eq)
  | n' + 2, hμ, E => DerivO.contractRep (n := n' + 1) (C_of_mem_μ hμ (by omega)) E

/-! ### Principal cases -/

/-- The premises of the left rule for `Aₘ` with principal formula `Aₘ`, context `Ψ` and
succedent `Cₖ` (all cut-free). -/
inductive LeftPrem : {m : M} → Prp m → Ctx M → (k : M) → Prp k → Type u
  | lolli {m k : M} {A B : Prp m} {C : Prp k} {Φ₁ Φ₂ : Ctx M} (h : Φ₁ ≥ₘ m) :
      (Φ₁ ⊩ᴼ A) → (⟨m, B⟩ ::ₘ Φ₂ ⊩ᴼ C) → LeftPrem (A ⊸ B) (Φ₁ + Φ₂) k C
  | tensor {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (A ⊗ B) Ψ k C
  | one {m k : M} {C : Prp k} {Ψ : Ctx M} : (Ψ ⊩ᴼ C) → LeftPrem (𝟏 : Prp m) Ψ k C
  | plus {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ Ψ ⊩ᴼ C) → (⟨m, B⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (A ⊕ₐ B) Ψ k C
  | zero {m k : M} {C : Prp k} {Ψ : Ctx M} : LeftPrem (𝟎 : Prp m) Ψ k C
  | amp₁ {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, A⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (A &ₐ B) Ψ k C
  | amp₂ {m k : M} {A B : Prp m} {C : Prp k} {Ψ : Ctx M} :
      (⟨m, B⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (A &ₐ B) Ψ k C
  | down {m l k : M} {h : m ≤ l} {A : Prp l} {C : Prp k} {Ψ : Ctx M} :
      (⟨l, A⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (.down h A) Ψ k C
  | up {k m l : M} {h : k ≤ m} {A : Prp k} {C : Prp l} {Ψ : Ctx M} (hl : l ≤ k) :
      (⟨k, A⟩ ::ₘ Ψ ⊩ᴼ C) → LeftPrem (.up h A) Ψ l C

/-- The principal cut of `Ψ₁ ⊩ Aₘ` (ending in a right rule) against a single left rule
on `Aₘ`. -/
def Prin (Ψ₁ : Ctx M) {m : M} (A : Prp m) : Type u :=
  ∀ (Ψ : Ctx M) (k : M) (C : Prp k), k ≤ m → LeftPrem A Ψ k C → Ψ₁ + Ψ ⊩ᴼ C

/-- The statement proved by induction on `ℰ` in `cutE`. -/
abbrev CutGoal (Ψ₁ : Ctx M) {m : M} (A : Prp m) (Γ : Ctx M) {k : M} (C : Prp k) : Type u :=
  ∀ {n : ℕ} {Ψ₂ : Ctx M}, Γ = rep n ⟨m, A⟩ + Ψ₂ → 0 < n → n ∈ μ m → k ≤ m → Ψ₁ + Ψ₂ ⊩ᴼ C

/-- Using the induction hypothesis on a premise of `ℰ` to remove `i` copies of `Aₘ`. -/
def removeCopies {Ψ₁ Γ Δ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {i : ℕ}
    (E : Γ ⊩ᴼ C) (ih : CutGoal Ψ₁ A Γ C)
    (hΓ : Γ = rep i ⟨m, A⟩ + Δ) (hμ : 0 < i → i ∈ μ m) (hk : 0 < i → k ≤ m) :
    cp Ψ₁ i + Δ ⊩ᴼ C :=
  if hi : i = 0 then
    E.cast (by rw [hΓ, hi]; simp)
  else
    have hi : 0 < i := Nat.pos_of_ne_zero hi
    (ih hΓ hi (hμ hi) (hk hi)).cast (by rw [cp_pos Ψ₁ hi])

/-! ### Induction on `ℰ` -/

variable [ModeOrder M]

local instance : DecidableEq M := ModeOrder.decidableEq M

/-- Multicut with `n > 0` copies, by recursion on `ℰ`, given the principal case `hprin`. -/
def cutE {Ψ₁ : Ctx M} {m : M} {A : Prp m} (hΨ₁ : Ψ₁ ≥ₘ m) (D : Ψ₁ ⊩ᴼ A)
    (hprin : Prin Ψ₁ A) : {Γ : Ctx M} → {k : M} → {C : Prp k} → (Γ ⊩ᴼ C) →
      ∀ {n : ℕ} {Ψ₂ : Ctx M}, Γ = rep n ⟨m, A⟩ + Ψ₂ → 0 < n → n ∈ μ m → k ≤ m → Ψ₁ + Ψ₂ ⊩ᴼ C
  | _, _, _, .idAtom p,
      n, Ψ₂, heq, hn, _, _ => by
    rcases consEqRepAdd (Γ := 0) heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨n', hx, rfl, hΓ⟩
    · exact absurd (zero_eq_rep_add hΓ).1 (by omega)
    · obtain ⟨-, rfl⟩ := zero_eq_rep_add hΓ
      cases hx
      exact D.cast (by simp)
  | _, _, _, .id _ B,
      n, Ψ₂, heq, hn, _, _ => by
    rcases consEqRepAdd (Γ := 0) heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨n', hx, rfl, hΓ⟩
    · exact absurd (zero_eq_rep_add hΓ).1 (by omega)
    · obtain ⟨-, rfl⟩ := zero_eq_rep_add hΓ
      cases hx
      exact D.cast (by simp)
  | _, _, _, .cut hc _ _ _ _, _, _, _, _, _, _ => nomatch hc
  | _, _, _, .weaken (Ψ := Ψ) (A := B) hW E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A Ψ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · exact DerivO.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.weaken hW (ih rfl hn hμ hk))
    · cases hx
      if hn' : n' = 0 then
        subst hn'
        exact DerivO.weakenCtx (hΨ₁.sigma_subset hW) (E₁.cast (by simp))
      else
        exact ih rfl (Nat.pos_of_ne_zero hn') (mem_μ_of_le hμ (Nat.pos_of_ne_zero hn') (by omega))
          hk
  | _, _, _, .contract (Ψ := Ψ) (A := B) hC E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.contract hC (X.cast (by ctx_eq)))
    · cases hx
      exact ih (n := n' + 1 + 1) (by ctx_eq) (by omega) (mem_μ_of_contr hC (by omega)) hk
  | _, _, _, .plusR₁ E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    exact .plusR₁ (ih heq hn hμ hk)
  | _, _, _, .plusR₂ E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    exact .plusR₂ (ih heq hn hμ hk)
  | _, _, _, .plusL (A := B) (B := B') E₁ E₂,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih₁ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    have ih₂ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₂
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X₁ := ih₁ (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      have X₂ := ih₂ (Ψ₂ := ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨_, B ⊕ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.plusL (X₁.cast (by ctx_eq)) (X₂.cast (by ctx_eq)))
    · cases hx
      have F₁ := removeCopies E₁ ih₁ (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.plus (F₁.cast (by ctx_eq)) (F₂.cast (by ctx_eq))))
  | _, _, _, .zeroL (m := m'),
      n, Ψ₂, heq, _, _, hk => by
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, _⟩ | ⟨n', hx, _, _⟩
    · exact DerivO.cast (Ψ := ⟨m', 𝟎⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) .zeroL
    · cases hx
      exact hprin _ _ _ hk .zero
  | _, _, _, .ampR E₁ E₂,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih₁ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    have ih₂ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₂
    exact .ampR (ih₁ heq hn hμ hk) (ih₂ heq hn hμ hk)
  | _, _, _, .ampL₁ (A := B) (B := B') E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.ampL₁ (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.amp₁ (F.cast (by ctx_eq))))
  | _, _, _, .ampL₂ (A := B) (B := B') E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.ampL₂ (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.amp₂ (F.cast (by ctx_eq))))
  | _, _, _, .topR, _, _, _, _, _, _ => .topR
  | _, _, _, .tensorR E₁ E₂,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih₁ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    have ih₂ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₂
    obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := addEqRepAdd heq
    have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
    have F₂ := removeCopies E₂ ih₂ rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
    exact combine2 (i := i) (j := j) hΨ₁ hn hμ ((DerivO.tensorR F₁ F₂).cast (by ctx_eq))
  | _, _, _, .tensorL (A := B) (B := B') E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ ⟨_, B'⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨_, B ⊗ B'⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.tensorL (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ ⟨_, B'⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.tensor (F.cast (by ctx_eq))))
  | _, _, _, .lolliR (A := B) E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    subst heq
    have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq) hn hμ hk
    exact .lolliR (X.cast (by ctx_eq))
  | _, _, _, .lolliL (m := m') (B := B') h E₁ E₂,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih₁ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    have ih₂ : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₂
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, hΓ⟩ | ⟨n', hx, rfl, hΓ⟩
    · obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := addEqRepAdd hΓ
      have him : 0 < i → m' ≤ m := fun hi => by
        have h' := h
        simp only [Ctx.atLeast_add, Ctx.atLeast_replicate] at h'
        exact h'.1.resolve_left (by omega)
      have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega)) him
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Δ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have hF₁ : (cp Ψ₁ i + Δ₁) ≥ₘ m' := by
        simp only [Ctx.atLeast_add] at h ⊢
        exact ⟨cp_atLeast (fun hi => hΨ₁.trans (him hi)), h.2⟩
      have X := DerivO.lolliL hF₁ F₁ (F₂.cast (Ψ' := ⟨_, B'⟩ ::ₘ (cp Ψ₁ j + Δ₂)) (by ctx_eq))
      exact combine2 (i := i) (j := j) hΨ₁ hn hμ (X.cast (by ctx_eq))
    · cases hx
      obtain ⟨i, j, Δ₁, Δ₂, rfl, rfl, rfl, rfl⟩ := addEqRepAdd hΓ
      have F₁ := removeCopies E₁ ih₁ rfl (fun h => mem_μ_of_le hμ h (by omega))
        (fun _ => le_rfl)
      have F₂ := removeCopies E₂ ih₂ (Δ := ⟨_, B'⟩ ::ₘ Δ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      have hF₁ : (cp Ψ₁ i + Δ₁) ≥ₘ m := by
        simp only [Ctx.atLeast_add] at h ⊢
        exact ⟨cp_atLeast (fun _ => hΨ₁), h.2⟩
      exact absorb2 (i := i) (j := j) hΨ₁ hμ
        (hprin _ _ _ hk
          (.lolli hF₁ F₁ (F₂.cast (Ψ' := ⟨_, B'⟩ ::ₘ (cp Ψ₁ j + Δ₂)) (by ctx_eq))))
  | _, _, _, .oneR,
      n, Ψ₂, heq, hn, _, _ => by
    exact absurd (zero_eq_rep_add heq).1 (by omega)
  | _, _, _, .oneL (m := m') E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · exact DerivO.cast (Ψ := ⟨m', 𝟏⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq) (.oneL (ih rfl hn hμ hk))
    · cases hx
      have F := removeCopies E₁ ih rfl (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega)) (hprin _ _ _ hk (.one F))
  | _, _, _, .downR (l := l) h E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    subst heq
    simp only [Ctx.atLeast_add, Ctx.atLeast_replicate] at h
    have hl : l ≤ m := h.1.resolve_left (by omega)
    exact .downR (by simp only [Ctx.atLeast_add]; exact ⟨hΨ₁.trans hl, h.2⟩) (ih rfl hn hμ hl)
  | _, _, _, .downL (m := m') (hml := hml) (A := B) E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨m', .down hml B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.downL (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.down (F.cast (by ctx_eq))))
  | _, _, _, .upR (hkm := hkm) E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    exact .upR (ih heq hn hμ (le_trans hkm hk))
  | _, _, _, .upL (m := m') (hkm := hkm) (A := B) hlk E₁,
      n, Ψ₂, heq, hn, hμ, hk => by
    have ih : CutGoal Ψ₁ A _ _ := cutE hΨ₁ D hprin E₁
    rcases consEqRepAdd heq with ⟨Ψ₂', rfl, rfl⟩ | ⟨n', hx, rfl, rfl⟩
    · have X := ih (Ψ₂ := ⟨_, B⟩ ::ₘ Ψ₂') (by ctx_eq) hn hμ hk
      exact DerivO.cast (Ψ := ⟨m', .up hkm B⟩ ::ₘ (Ψ₁ + Ψ₂')) (by ctx_eq)
        (.upL hlk (X.cast (by ctx_eq)))
    · cases hx
      have F := removeCopies E₁ ih (Δ := ⟨_, B⟩ ::ₘ Ψ₂) (by ctx_eq)
        (fun h => mem_μ_of_le hμ h (by omega)) (fun _ => hk)
      exact absorb (i := n') hΨ₁ (zero_or_C hμ (by omega))
        (hprin _ _ _ hk (.up hlk (F.cast (by ctx_eq))))

/-- `cutE` extended to `n = 0` (a weakening of `Ψ₁`). -/
def cutE' {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} {n : ℕ}
    (hΨ₁ : Ψ₁ ≥ₘ m) (D : Ψ₁ ⊩ᴼ A) (hprin : Prin Ψ₁ A) (hμ : n ∈ μ m) (hk : k ≤ m)
    (E : rep n ⟨m, A⟩ + Ψ₂ ⊩ᴼ C) : Ψ₁ + Ψ₂ ⊩ᴼ C :=
  if hn : n = 0 then
    DerivO.weakenCtx (hΨ₁.sigma_subset (W_of_zero_mem_μ (hn ▸ hμ)))
      (E.cast (by simp [hn]))
  else cutE hΨ₁ D hprin E rfl (Nat.pos_of_ne_zero hn) hμ hk

/-! ### Induction on `𝒟` -/

/-- Multicut admissibility for a fixed cut formula `Aₘ`, as a function on derivations. -/
structure CutOK {m : M} (A : Prp m) : Type u where
  /-- The multicut transformation for the cut formula `Aₘ`. -/
  run : ∀ {Ψ₁ Ψ₂ : Ctx M} {k : M} {n : ℕ} {C : Prp k}, Ψ₁ ≥ₘ m → k ≤ m → n ∈ μ m →
    (Ψ₁ ⊩ᴼ A) → (rep n ⟨m, A⟩ + Ψ₂ ⊩ᴼ C) → Ψ₁ + Ψ₂ ⊩ᴼ C

/-- A single cut (`n = 1`) from `CutOK`. -/
def CutOK.cut1 {m k : M} {A : Prp m} {C : Prp k} {Ψ₁ Ψ₂ : Ctx M} (h : CutOK A)
    (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) (d : Ψ₁ ⊩ᴼ A) (e : ⟨m, A⟩ ::ₘ Ψ₂ ⊩ᴼ C) : Ψ₁ + Ψ₂ ⊩ᴼ C :=
  h.run h₁ h₂ (one_mem_μ m) d (e.cast (by simp))

/-- Multicut, by recursion on `𝒟`, assuming admissibility for all smaller cut formulas. -/
def stepD : {Ψ₁ : Ctx M} → {m : M} → {A : Prp m} → (D : Ψ₁ ⊩ᴼ A) →
    (∀ {l : M} (B : Prp l), B.size < A.size → CutOK B) → Ψ₁ ≥ₘ m →
    ∀ {n : ℕ} {Ψ₂ : Ctx M} {k : M} {C : Prp k}, n ∈ μ m → k ≤ m →
      (rep n ⟨m, A⟩ + Ψ₂ ⊩ᴼ C) → Ψ₁ + Ψ₂ ⊩ᴼ C
  -- identity cases
  | _, _, _, .idAtom _ => by
    intro _ _ n Ψ₂ k C hμ _ E
    exact (idCut hμ E).cast (by ctx_eq)
  | _, _, _, .id _ _ => by
    intro _ _ n Ψ₂ k C hμ _ E
    exact (idCut hμ E).cast (by ctx_eq)
  | _, _, _, .cut hc _ _ _ _ => nomatch hc
  -- commuting cases: `Aₘ` is not principal in `𝒟`
  | _, _, _, .weaken (Ψ := Ψ) (A := B) hW D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    simp only [Ctx.atLeast_cons] at hΨ₁
    exact DerivO.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.weaken hW (ih ihA hΨ₁.2 hμ hk E))
  | _, _, _, .contract (Ψ := Ψ) (A := B) hC D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.1, hΨ₁.2⟩)
      hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.contract hC (X.cast (by ctx_eq)))
  | _, _, _, .plusL (Ψ := Ψ) (A := B) (B := B') D₁ D₂ => by
    have ih₁ := stepD D₁
    have ih₂ := stepD D₂
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X₁ := ih₁ ihA (by simpa using hΨ₁) hμ hk E
    have X₂ := ih₂ ihA (by simpa using hΨ₁) hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B ⊕ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.plusL (X₁.cast (by ctx_eq)) (X₂.cast (by ctx_eq)))
  | _, _, _, .zeroL (Ψ := Ψ) (m := m') => by
    intro _ _ n Ψ₂ k C _ _ _
    exact DerivO.cast (Ψ := ⟨m', 𝟎⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) .zeroL
  | _, _, _, .ampL₁ (Ψ := Ψ) (A := B) (B := B') D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simpa using hΨ₁) hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.ampL₁ (X.cast (by ctx_eq)))
  | _, _, _, .ampL₂ (Ψ := Ψ) (A := B) (B := B') D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simpa using hΨ₁) hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B &ₐ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.ampL₂ (X.cast (by ctx_eq)))
  | _, _, _, .tensorL (Ψ := Ψ) (A := B) (B := B') D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.1, hΨ₁.2⟩)
      hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B ⊗ B'⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.tensorL (X.cast (by ctx_eq)))
  | _, _, _, .lolliL (Ψ₁ := Φ₁) (Ψ₂ := Φ₂) (A := B) (B := B') h D₁ D₂ => by
    have ih₂ := stepD D₂
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih₂ ihA
      (by simp only [Ctx.atLeast_cons, Ctx.atLeast_add] at hΨ₁ ⊢; exact ⟨hΨ₁.1, hΨ₁.2.2⟩)
      hμ hk E
    exact DerivO.cast (Ψ := ⟨_, B ⊸ B'⟩ ::ₘ (Φ₁ + (Φ₂ + Ψ₂))) (by ctx_eq)
      (.lolliL h D₁ (X.cast (by ctx_eq)))
  | _, _, _, .oneL (Ψ := Ψ) (m := m') D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    simp only [Ctx.atLeast_cons] at hΨ₁
    exact DerivO.cast (Ψ := ⟨m', 𝟏⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq) (.oneL (ih ihA hΨ₁.2 hμ hk E))
  | _, _, _, .downL (Ψ := Ψ) (m := m') (hml := hml) (A := B) D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA
      (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hΨ₁.1.trans hml, hΨ₁.2⟩) hμ hk E
    exact DerivO.cast (Ψ := ⟨m', .down hml B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.downL (X.cast (by ctx_eq)))
  | _, _, _, .upL (Ψ := Ψ) (m := m') (hkm := hkm) (A := B) hlk D₁ => by
    have ih := stepD D₁
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    have X := ih ihA (by simp only [Ctx.atLeast_cons] at hΨ₁ ⊢; exact ⟨hlk, hΨ₁.2⟩) hμ hk E
    exact DerivO.cast (Ψ := ⟨m', .up hkm B⟩ ::ₘ (Ψ + Ψ₂)) (by ctx_eq)
      (.upL (hk.trans hlk) (X.cast (by ctx_eq)))
  -- `𝒟` ends in a right rule: go on to `ℰ`, providing the principal case
  | _, _, _, .plusR₁ (A := B) D₁ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.plusR₁ D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | plus F₁ F₂ => exact (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F₁
  | _, _, _, .plusR₂ (B := B') D₁ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.plusR₂ D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | plus F₁ F₂ => exact (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F₂
  | _, _, _, .ampR (A := B) (B := B') D₁ D₂ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.ampR D₁ D₂) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | amp₁ F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₁ F
    | amp₂ F => exact (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁ hk' D₂ F
  | _, _, _, .topR => by
    intro _ hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ .topR ?_ hμ hk E
    -- there is no left rule for `⊤`
    intro Ψ' k' C' _ hL
    cases hL
  | _, _, _, .tensorR (Ψ₁ := Φ₁) (Ψ₂ := Φ₂) (A := B) (B := B') D₁ D₂ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.tensorR D₁ D₂) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | tensor F =>
      simp only [Ctx.atLeast_add] at hΨ₁
      have G := (ihA B (by simp only [Prp.size]; omega)).cut1 hΨ₁.1 hk' D₁ F
      have H := (ihA B' (by simp only [Prp.size]; omega)).cut1 hΨ₁.2 hk' D₂
        (G.cast (Ψ' := ⟨_, B'⟩ ::ₘ (Φ₁ + Ψ')) (by ctx_eq))
      exact H.cast (by ctx_eq)
  | _, _, _, .lolliR (A := B) (B := B') D₁ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.lolliR D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | lolli hΦ₁ F₁ F₂ =>
      have G := (ihA B (by simp only [Prp.size]; omega)).cut1 hΦ₁ le_rfl F₁ D₁
      have H := (ihA B' (by simp only [Prp.size]; omega)).cut1
        (by simp only [Ctx.atLeast_add]; exact ⟨hΦ₁, hΨ₁⟩) hk' G F₂
      exact H.cast (by ctx_eq)
  | _, _, _, .oneR => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ .oneR ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | one F => exact F.cast (by simp)
  | _, _, _, .downR (hml := hml) (A := B) h D₁ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.downR h D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | down F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 h (hk'.trans hml) D₁ F
  | _, _, _, .upR (hkm := hkm) (A := B) D₁ => by
    intro ihA hΨ₁ n Ψ₂ k C hμ hk E
    refine cutE' hΨ₁ (.upR D₁) ?_ hμ hk E
    intro Ψ' k' C' hk' hL
    cases hL with
    | up hl F => exact (ihA B (by simp only [Prp.size]; omega)).cut1 (hΨ₁.trans hkm) hl D₁ F

/-- Multicut for every cut formula, by recursion on its size. -/
def cutOK_of_size : (s : ℕ) → {m : M} → (A : Prp m) → A.size < s → CutOK A
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | s + 1, _, _, _ =>
    ⟨fun h₁ h₂ hμ D E => stepD D (fun B _ => cutOK_of_size s B (by omega)) h₁ hμ h₂ E⟩

/-- **Theorem 1, as a program.** Eliminating a multicut between two cut-free derivations. -/
def multicut {Ψ₁ Ψ₂ : Ctx M} {m k : M} {n : ℕ} {A : Prp m} {C : Prp k}
    (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) (hμ : n ∈ μ m) (D : Ψ₁ ⊩ᴼ A)
    (E : rep n ⟨m, A⟩ + Ψ₂ ⊩ᴼ C) : Ψ₁ + Ψ₂ ⊩ᴼ C :=
  (cutOK_of_size _ A (Nat.lt_succ_self _)).run h₁ h₂ hμ D E

/-- **Theorem 2, as a program.** Cut elimination: removes the cuts of a derivation one at a
time, innermost first. -/
def cutElim : {Ψ : Ctx M} → {k : M} → {C : Prp k} → (Ψ ⊢ᴼ C) → (Ψ ⊩ᴼ C)
  | _, _, _, .idAtom n => .idAtom n
  | _, _, _, .id hi A => .id hi A
  | _, _, _, .cut _ h₁ h₂ d e =>
    multicut (n := 1) h₁ h₂ (one_mem_μ _) (cutElim d) ((cutElim e).cast (by simp))
  | _, _, _, .weaken hW d => .weaken hW (cutElim d)
  | _, _, _, .contract hC d => .contract hC (cutElim d)
  | _, _, _, .plusR₁ d => .plusR₁ (cutElim d)
  | _, _, _, .plusR₂ d => .plusR₂ (cutElim d)
  | _, _, _, .plusL d e => .plusL (cutElim d) (cutElim e)
  | _, _, _, .zeroL => .zeroL
  | _, _, _, .ampR d e => .ampR (cutElim d) (cutElim e)
  | _, _, _, .ampL₁ d => .ampL₁ (cutElim d)
  | _, _, _, .ampL₂ d => .ampL₂ (cutElim d)
  | _, _, _, .topR => .topR
  | _, _, _, .tensorR d e => .tensorR (cutElim d) (cutElim e)
  | _, _, _, .tensorL d => .tensorL (cutElim d)
  | _, _, _, .lolliR d => .lolliR (cutElim d)
  | _, _, _, .lolliL h d e => .lolliL h (cutElim d) (cutElim e)
  | _, _, _, .oneR => .oneR
  | _, _, _, .oneL d => .oneL (cutElim d)
  | _, _, _, .downR h d => .downR h (cutElim d)
  | _, _, _, .downL d => .downL (cutElim d)
  | _, _, _, .upR d => .upR (cutElim d)
  | _, _, _, .upL h d => .upL h (cutElim d)

/-- The program `multicut` re-proves Theorem 1 of `AdjointLogic.Multicut`. -/
theorem multicutAdmissible : MulticutAdmissible M := fun h₁ h₂ hμ D E =>
  (multicut h₁ h₂ hμ (DerivO.nonempty_of_deriv D).some
    (DerivO.nonempty_of_deriv E).some).toDeriv

/-- The program `cutElim` re-proves Theorem 2 of `AdjointLogic.Multicut`. -/
theorem cutElimination : CutElimination M := fun d =>
  (cutElim (DerivO.nonempty_of_deriv d).some).toDeriv

end Ordered

end AdjointLogic
