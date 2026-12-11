import AI_SANDBOX.AdjointLogic2.Basic

/-!
# ADJᴱ: adjoint logic with explicit structural rules (Figure 2.1)

`Deriv cutOK idOK Ψ k C` is the derivability of the sequent `Ψ ⊢ Cₖ`.
The two Boolean parameters select a fragment:

* `cutOK = true` allows the `cut` rule; `cutOK = false` gives cut-free derivations;
* `idOK = true` allows the identity rule at every proposition; `idOK = false` allows it
  only at atomic propositions (used for identity expansion, Theorem 3).

Atomic identities `idAtom` are always available.

As in the thesis, rules are read bottom-up: we *presuppose* that the conclusion satisfies
the declaration of independence (`Ψ ≥ₘ k`), and the side conditions on modes guarantee that
the premises do too. The inductive definition itself does not check the presupposition;
`AdjointLogic.Independence` proves that the side conditions indeed suffice.

Notation:
* `Ψ ⊢ᴱ C` : derivable in ADJᴱ (with cut),
* `Ψ ⊩ᴱ C` : derivable in ADJᴱ without cut (weakening and contraction allowed).
-/

universe u

namespace AdjointLogic

variable {M : Type u} [AdjointModes M]

open StructRule

/-- Derivations of ADJᴱ (Figure 2.1), with binary and nullary choice. -/
inductive Deriv (cutOK idOK : Bool) : Ctx M → (k : M) → Prp k → Prop
  /-- identity at an atomic proposition -/
  | idAtom {m : M} (n : ℕ) : Deriv cutOK idOK {⟨m, .atom n⟩} m (.atom n)
  /-- identity `Aₘ ⊢ Aₘ` -/
  | id (hi : idOK = true) {m : M} (A : Prp m) : Deriv cutOK idOK {⟨m, A⟩} m A
  /-- `Ψ₁ ≥ m ≥ k,  Ψ₁ ⊢ Aₘ,  Ψ₂, Aₘ ⊢ Cₖ  ⟹  Ψ₁, Ψ₂ ⊢ Cₖ` -/
  | cut (hc : cutOK = true) {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}
      (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) :
      Deriv cutOK idOK Ψ₁ m A → Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ₂) k C →
      Deriv cutOK idOK (Ψ₁ + Ψ₂) k C
  /-- `W ∈ σ(m),  Ψ ⊢ Cₖ  ⟹  Ψ, Aₘ ⊢ Cₖ` -/
  | weaken {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} (hW : W ∈ σ m) :
      Deriv cutOK idOK Ψ k C → Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  /-- `C ∈ σ(m),  Ψ, Aₘ, Aₘ ⊢ Cₖ  ⟹  Ψ, Aₘ ⊢ Cₖ` -/
  | contract {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k} (hC : StructRule.C ∈ σ m) :
      Deriv cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ Ψ) k C → Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  /-- `⊕R₁` -/
  | plusR₁ {Ψ : Ctx M} {m : M} {A B : Prp m} :
      Deriv cutOK idOK Ψ m A → Deriv cutOK idOK Ψ m (A ⊕ₐ B)
  /-- `⊕R₂` -/
  | plusR₂ {Ψ : Ctx M} {m : M} {A B : Prp m} :
      Deriv cutOK idOK Ψ m B → Deriv cutOK idOK Ψ m (A ⊕ₐ B)
  /-- `⊕L` -/
  | plusL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → Deriv cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C →
      Deriv cutOK idOK (⟨m, A ⊕ₐ B⟩ ::ₘ Ψ) k C
  /-- `0L`: `Ψ, 0ₘ ⊢ Cₖ` (no premises) -/
  | zeroL {Ψ : Ctx M} {m k : M} {C : Prp k} : Deriv cutOK idOK (⟨m, 𝟎⟩ ::ₘ Ψ) k C
  /-- `&R` -/
  | ampR {Ψ : Ctx M} {m : M} {A B : Prp m} :
      Deriv cutOK idOK Ψ m A → Deriv cutOK idOK Ψ m B → Deriv cutOK idOK Ψ m (A &ₐ B)
  /-- `&L₁` -/
  | ampL₁ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → Deriv cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  /-- `&L₂` -/
  | ampL₂ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      Deriv cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C → Deriv cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  /-- `⊤R`: `Ψ ⊢ ⊤ₘ` (no premises) -/
  | topR {Ψ : Ctx M} {m : M} : Deriv cutOK idOK Ψ m ⊤ₐ
  /-- `⊗R` -/
  | tensorR {Ψ₁ Ψ₂ : Ctx M} {m : M} {A B : Prp m} :
      Deriv cutOK idOK Ψ₁ m A → Deriv cutOK idOK Ψ₂ m B →
      Deriv cutOK idOK (Ψ₁ + Ψ₂) m (A ⊗ B)
  /-- `⊗L` -/
  | tensorL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} :
      Deriv cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Ψ) k C →
      Deriv cutOK idOK (⟨m, A ⊗ B⟩ ::ₘ Ψ) k C
  /-- `⊸R` -/
  | lolliR {Ψ : Ctx M} {m : M} {A B : Prp m} :
      Deriv cutOK idOK (⟨m, A⟩ ::ₘ Ψ) m B → Deriv cutOK idOK Ψ m (A ⊸ B)
  /-- `Ψ₁ ≥ m,  Ψ₁ ⊢ Aₘ,  Ψ₂, Bₘ ⊢ Cₖ  ⟹  Ψ₁, Ψ₂, Aₘ ⊸ Bₘ ⊢ Cₖ` -/
  | lolliL {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (h : Ψ₁ ≥ₘ m) :
      Deriv cutOK idOK Ψ₁ m A → Deriv cutOK idOK (⟨m, B⟩ ::ₘ Ψ₂) k C →
      Deriv cutOK idOK (⟨m, A ⊸ B⟩ ::ₘ (Ψ₁ + Ψ₂)) k C
  /-- `· ⊢ 1ₘ` -/
  | oneR {m : M} : Deriv cutOK idOK 0 m 𝟏
  /-- `1L` -/
  | oneL {Ψ : Ctx M} {m k : M} {C : Prp k} :
      Deriv cutOK idOK Ψ k C → Deriv cutOK idOK (⟨m, 𝟏⟩ ::ₘ Ψ) k C
  /-- `Ψ ≥ l,  Ψ ⊢ Aₗ  ⟹  Ψ ⊢ ↓ˡₘ Aₗ` -/
  | downR {Ψ : Ctx M} {m l : M} {hml : m ≤ l} {A : Prp l} (h : Ψ ≥ₘ l) :
      Deriv cutOK idOK Ψ l A → Deriv cutOK idOK Ψ m (.down hml A)
  /-- `Ψ, Aₗ ⊢ Cₖ  ⟹  Ψ, ↓ˡₘ Aₗ ⊢ Cₖ` -/
  | downL {Ψ : Ctx M} {m l k : M} {hml : m ≤ l} {A : Prp l} {C : Prp k} :
      Deriv cutOK idOK (⟨l, A⟩ ::ₘ Ψ) k C → Deriv cutOK idOK (⟨m, .down hml A⟩ ::ₘ Ψ) k C
  /-- `Ψ ⊢ Aₖ  ⟹  Ψ ⊢ ↑ᵐₖ Aₖ` -/
  | upR {Ψ : Ctx M} {k m : M} {hkm : k ≤ m} {A : Prp k} :
      Deriv cutOK idOK Ψ k A → Deriv cutOK idOK Ψ m (.up hkm A)
  /-- `k ≥ l,  Ψ, Aₖ ⊢ Cₗ  ⟹  Ψ, ↑ᵐₖ Aₖ ⊢ Cₗ` -/
  | upL {Ψ : Ctx M} {k m l : M} {hkm : k ≤ m} {A : Prp k} {C : Prp l} (h : l ≤ k) :
      Deriv cutOK idOK (⟨k, A⟩ ::ₘ Ψ) l C → Deriv cutOK idOK (⟨m, .up hkm A⟩ ::ₘ Ψ) l C

/-- `Ψ ⊢ᴱ C`: derivability in ADJᴱ. -/
scoped notation:26 Ψ:27 " ⊢ᴱ " C:27 => Deriv true true Ψ _ C
/-- `Ψ ⊩ᴱ C`: cut-free derivability in ADJᴱ. -/
scoped notation:26 Ψ:27 " ⊩ᴱ " C:27 => Deriv false true Ψ _ C

/-- A sequent `Ψ ⊢ Cₖ` is well-formed when it satisfies the declaration of independence. -/
def WellFormed (Ψ : Ctx M) (k : M) : Prop := Ψ ≥ₘ k

namespace Deriv

variable {c i : Bool} {Ψ Ψ' : Ctx M} {k : M} {C : Prp k}

/-- Transport a derivation along an equality of contexts (e.g. a reordering). -/
theorem cast (h : Ψ = Ψ') (d : Deriv c i Ψ k C) : Deriv c i Ψ' k C := h ▸ d

/-- Identity in the `a ::ₘ 0` form. -/
theorem id' (hi : i = true) {m : M} (A : Prp m) : Deriv c i (⟨m, A⟩ ::ₘ 0) m A :=
  Deriv.id hi A

/-- General transformation principle: a derivation can be rebuilt in another fragment,
provided that the identity and cut rules of the source can be simulated in the target. -/
theorem map {c' i' : Bool}
    (hid : ∀ {m : M} (A : Prp m), i = true → Deriv c' i' {⟨m, A⟩} m A)
    (hcut : ∀ {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}, c = true →
      Ψ₁ ≥ₘ m → k ≤ m → Deriv c' i' Ψ₁ m A → Deriv c' i' (⟨m, A⟩ ::ₘ Ψ₂) k C →
      Deriv c' i' (Ψ₁ + Ψ₂) k C)
    (d : Deriv c i Ψ k C) : Deriv c' i' Ψ k C := by
  induction d with
  | idAtom n => exact .idAtom n
  | id hi A => exact hid A hi
  | cut hc h₁ h₂ _ _ ih₁ ih₂ => exact hcut hc h₁ h₂ ih₁ ih₂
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

/-- Enlarging the set of allowed rules preserves derivability. -/
theorem mono {c' i' : Bool} (hc : c = true → c' = true) (hi : i = true → i' = true)
    (d : Deriv c i Ψ k C) : Deriv c' i' Ψ k C :=
  d.map (fun A h => .id (hi h) A) (fun h => .cut (hc h))

/-- A cut-free derivation is a derivation. -/
theorem ofCutFree (d : Ψ ⊩ᴱ C) : Ψ ⊢ᴱ C := d.mono (fun _ => rfl) (fun h => h)

/-! ### Structural rules on several hypotheses -/

/-- Weakening a whole context `Δ` with `W ∈ σ(Δ)`. -/
theorem weakenCtx {Δ : Ctx M} (hW : W ∈ Δ.sigma) (d : Deriv c i Ψ k C) :
    Deriv c i (Δ + Ψ) k C := by
  induction Δ using Multiset.induction_on with
  | empty => simpa using d
  | cons a Δ ih =>
    simp only [Ctx.sigma_cons, Set.mem_inter_iff] at hW
    exact (Deriv.weaken (A := a.2) hW.1 (ih hW.2)).cast (by simp)

/-- Contracting `n + 1` copies of a hypothesis into one. -/
theorem contractRep {m : M} {A : Prp m} (hC : StructRule.C ∈ σ m) :
    ∀ {n : ℕ} {Ψ : Ctx M},
      Deriv c i (Multiset.replicate (n + 1) ⟨m, A⟩ + Ψ) k C → Deriv c i (⟨m, A⟩ ::ₘ Ψ) k C
  | 0, Ψ, d => d.cast (by simp)
  | n + 1, Ψ, d => by
    have d' : Deriv c i (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ (Multiset.replicate n ⟨m, A⟩ + Ψ)) k C :=
      d.cast (by simp [Multiset.replicate_succ])
    exact contractRep hC (n := n) ((Deriv.contract hC d').cast (by simp [Multiset.replicate_succ]))

/-- Contracting a whole duplicated context `Δ, Δ` into `Δ`, when `C ∈ σ(Δ)`. -/
theorem contractCtx {Δ : Ctx M} (hC : StructRule.C ∈ Δ.sigma) :
    ∀ {Ψ : Ctx M}, Deriv c i (Δ + Δ + Ψ) k C → Deriv c i (Δ + Ψ) k C := by
  induction Δ using Multiset.induction_on with
  | empty => intro Ψ d; simpa using d
  | cons a Δ ih =>
    intro Ψ d
    simp only [Ctx.sigma_cons, Set.mem_inter_iff] at hC
    have d₁ : Deriv c i (⟨a.1, a.2⟩ ::ₘ ⟨a.1, a.2⟩ ::ₘ (Δ + Δ + Ψ)) k C := d.cast (by
      simp only [Multiset.cons_add, Multiset.add_cons])
    have d₂ := (Deriv.contract hC.1 d₁).cast (Ψ' := Δ + Δ + (a ::ₘ Ψ)) (by
      simp only [Multiset.add_cons])
    exact (ih hC.2 d₂).cast (by simp only [Multiset.add_cons, Multiset.cons_add])

/-! ### Multicut -/

/-- The multicut rule `cut(n)` is derivable in ADJᴱ from cut, weakening and contraction:
`Ψ₁ ≥ m ≥ k,  n ∈ μ(m),  Ψ₁ ⊢ Aₘ,  Ψ₂, Aₘⁿ ⊢ Cₖ  ⟹  Ψ₁, Ψ₂ ⊢ Cₖ`. -/
theorem multicut {Ψ₁ Ψ₂ : Ctx M} {m : M} {A : Prp m} {n : ℕ}
    (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) (hn : n ∈ μ m)
    (d : Deriv true i Ψ₁ m A) (e : Deriv true i (Multiset.replicate n ⟨m, A⟩ + Ψ₂) k C) :
    Deriv true i (Ψ₁ + Ψ₂) k C := by
  rcases hn with ⟨rfl, hW⟩ | rfl | ⟨hn, hC⟩
  · exact .cut rfl h₁ h₂ d (.weaken hW (e.cast (by simp)))
  · exact .cut rfl h₁ h₂ d (e.cast (by simp))
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact .cut rfl h₁ h₂ d (contractRep hC e)

/-- Conversely, weakening is the instance `cut(0)` of multicut (with an identity). -/
theorem weaken_eq_multicut_zero {m : M} {A : Prp m} (hW : W ∈ σ m)
    (hk : k ≤ m) (e : Deriv true true Ψ k C) : Deriv true true (⟨m, A⟩ ::ₘ Ψ) k C :=
  (multicut (n := 0) (Ψ₂ := Ψ) (by simp) hk (zero_mem_μ hW) (.id rfl A) (e.cast (by simp))).cast
    (by simp)

/-- Contraction is the instance `cut(2)` of multicut (with an identity). -/
theorem contract_eq_multicut_two {m : M} {A : Prp m} (hC : StructRule.C ∈ σ m)
    (hk : k ≤ m) (e : Deriv true true (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ Ψ) k C) :
    Deriv true true (⟨m, A⟩ ::ₘ Ψ) k C :=
  (multicut (n := 2) (Ψ₂ := Ψ) (by simp) hk (mem_μ_of_contr hC (by omega)) (.id rfl A)
    (e.cast (by simp [Multiset.replicate_succ]))).cast (by simp)

end Deriv

/-! ### Statements of the main metatheorems (proved in `AdjointLogic.Multicut`) -/

/-- Theorem 1 (Admissibility of multicut in ADJᴱ): if `Ψ₁ ≥ m ≥ k`, `n ∈ μ(m)`,
`Ψ₁ ⊩ᴱ Aₘ` and `Ψ₂, Aₘⁿ ⊩ᴱ Cₖ`, then `Ψ₁, Ψ₂ ⊩ᴱ Cₖ`. -/
def MulticutAdmissible (M : Type u) [AdjointModes M] : Prop :=
  ∀ {Ψ₁ Ψ₂ : Ctx M} {m k : M} {n : ℕ} {A : Prp m} {C : Prp k},
    Ψ₁ ≥ₘ m → k ≤ m → n ∈ μ m → (Ψ₁ ⊩ᴱ A) →
    (Multiset.replicate n ⟨m, A⟩ + Ψ₂ ⊩ᴱ C) → (Ψ₁ + Ψ₂ ⊩ᴱ C)

/-- Theorem 2 (Cut elimination for ADJᴱ): if `Ψ ⊢ᴱ Aₘ` then `Ψ ⊩ᴱ Aₘ`. -/
def CutElimination (M : Type u) [AdjointModes M] : Prop :=
  ∀ {Ψ : Ctx M} {k : M} {C : Prp k}, (Ψ ⊢ᴱ C) → (Ψ ⊩ᴱ C)

/-- Admissibility of multicut yields cut elimination, by removing cuts one at a time
(each cut is the instance `n = 1` of multicut). -/
theorem cutElimination_of_multicutAdmissible (h : MulticutAdmissible M) :
    CutElimination M := fun d =>
  d.map (fun A hi => .id hi A) (fun _ h₁ h₂ d e =>
    h (n := 1) h₁ h₂ (one_mem_μ _) d (e.cast (by simp)))

end AdjointLogic
