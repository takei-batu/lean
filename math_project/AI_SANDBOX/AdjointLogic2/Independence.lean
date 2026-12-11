import AI_SANDBOX.AdjointLogic2.ADJE

/-!
# The declaration of independence is an invariant of ADJᴱ

The thesis reads the rules of Figure 2.1 bottom-up: *assuming* the conclusion is
well-formed (`Ψ ≥ₘ k`), the side conditions on modes ensure that the premises are as well.

To check this formally, we define `DerivI`, a copy of `Deriv` in which **every** sequent of
the derivation is required to be well-formed, and prove that a `Deriv` derivation of a
well-formed sequent is a `DerivI` derivation (`Deriv.toDerivI`), and conversely
(`DerivI.toDeriv`, `DerivI.wf`).
-/

universe u

namespace AdjointLogic

variable {M : Type u} [AdjointModes M]

open StructRule

/-- ADJᴱ derivations in which every sequent satisfies the declaration of independence
(the extra hypothesis `wf` of each rule). -/
inductive DerivI (cutOK idOK : Bool) : Ctx M → (k : M) → Prp k → Prop
  | idAtom {m : M} (n : ℕ) : DerivI cutOK idOK {⟨m, .atom n⟩} m (.atom n)
  | id (hi : idOK = true) {m : M} (A : Prp m) : DerivI cutOK idOK {⟨m, A⟩} m A
  | cut (hc : cutOK = true) {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}
      (wf : (Ψ₁ + Ψ₂) ≥ₘ k) (h₁ : Ψ₁ ≥ₘ m) (h₂ : k ≤ m) :
      DerivI cutOK idOK Ψ₁ m A → DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ₂) k C →
      DerivI cutOK idOK (Ψ₁ + Ψ₂) k C
  | weaken {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}
      (wf : (⟨m, A⟩ ::ₘ Ψ) ≥ₘ k) (hW : W ∈ σ m) :
      DerivI cutOK idOK Ψ k C → DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  | contract {Ψ : Ctx M} {m k : M} {A : Prp m} {C : Prp k}
      (wf : (⟨m, A⟩ ::ₘ Ψ) ≥ₘ k) (hC : StructRule.C ∈ σ m) :
      DerivI cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, A⟩ ::ₘ Ψ) k C → DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C
  | plusR₁ {Ψ : Ctx M} {m : M} {A B : Prp m} (wf : Ψ ≥ₘ m) :
      DerivI cutOK idOK Ψ m A → DerivI cutOK idOK Ψ m (A ⊕ₐ B)
  | plusR₂ {Ψ : Ctx M} {m : M} {A B : Prp m} (wf : Ψ ≥ₘ m) :
      DerivI cutOK idOK Ψ m B → DerivI cutOK idOK Ψ m (A ⊕ₐ B)
  | plusL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (wf : (⟨m, A ⊕ₐ B⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → DerivI cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C →
      DerivI cutOK idOK (⟨m, A ⊕ₐ B⟩ ::ₘ Ψ) k C
  | zeroL {Ψ : Ctx M} {m k : M} {C : Prp k} (wf : (⟨m, 𝟎⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨m, 𝟎⟩ ::ₘ Ψ) k C
  | ampR {Ψ : Ctx M} {m : M} {A B : Prp m} (wf : Ψ ≥ₘ m) :
      DerivI cutOK idOK Ψ m A → DerivI cutOK idOK Ψ m B → DerivI cutOK idOK Ψ m (A &ₐ B)
  | ampL₁ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (wf : (⟨m, A &ₐ B⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ) k C → DerivI cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  | ampL₂ {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (wf : (⟨m, A &ₐ B⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨m, B⟩ ::ₘ Ψ) k C → DerivI cutOK idOK (⟨m, A &ₐ B⟩ ::ₘ Ψ) k C
  | topR {Ψ : Ctx M} {m : M} (wf : Ψ ≥ₘ m) : DerivI cutOK idOK Ψ m ⊤ₐ
  | tensorR {Ψ₁ Ψ₂ : Ctx M} {m : M} {A B : Prp m} (wf : (Ψ₁ + Ψ₂) ≥ₘ m) :
      DerivI cutOK idOK Ψ₁ m A → DerivI cutOK idOK Ψ₂ m B →
      DerivI cutOK idOK (Ψ₁ + Ψ₂) m (A ⊗ B)
  | tensorL {Ψ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k} (wf : (⟨m, A ⊗ B⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨m, A⟩ ::ₘ ⟨m, B⟩ ::ₘ Ψ) k C →
      DerivI cutOK idOK (⟨m, A ⊗ B⟩ ::ₘ Ψ) k C
  | lolliR {Ψ : Ctx M} {m : M} {A B : Prp m} (wf : Ψ ≥ₘ m) :
      DerivI cutOK idOK (⟨m, A⟩ ::ₘ Ψ) m B → DerivI cutOK idOK Ψ m (A ⊸ B)
  | lolliL {Ψ₁ Ψ₂ : Ctx M} {m k : M} {A B : Prp m} {C : Prp k}
      (wf : (⟨m, A ⊸ B⟩ ::ₘ (Ψ₁ + Ψ₂)) ≥ₘ k) (h : Ψ₁ ≥ₘ m) :
      DerivI cutOK idOK Ψ₁ m A → DerivI cutOK idOK (⟨m, B⟩ ::ₘ Ψ₂) k C →
      DerivI cutOK idOK (⟨m, A ⊸ B⟩ ::ₘ (Ψ₁ + Ψ₂)) k C
  | oneR {m : M} : DerivI cutOK idOK 0 m 𝟏
  | oneL {Ψ : Ctx M} {m k : M} {C : Prp k} (wf : (⟨m, 𝟏⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK Ψ k C → DerivI cutOK idOK (⟨m, 𝟏⟩ ::ₘ Ψ) k C
  | downR {Ψ : Ctx M} {m l : M} {hml : m ≤ l} {A : Prp l} (wf : Ψ ≥ₘ m) (h : Ψ ≥ₘ l) :
      DerivI cutOK idOK Ψ l A → DerivI cutOK idOK Ψ m (.down hml A)
  | downL {Ψ : Ctx M} {m l k : M} {hml : m ≤ l} {A : Prp l} {C : Prp k}
      (wf : (⟨m, .down hml A⟩ ::ₘ Ψ) ≥ₘ k) :
      DerivI cutOK idOK (⟨l, A⟩ ::ₘ Ψ) k C → DerivI cutOK idOK (⟨m, .down hml A⟩ ::ₘ Ψ) k C
  | upR {Ψ : Ctx M} {k m : M} {hkm : k ≤ m} {A : Prp k} (wf : Ψ ≥ₘ m) :
      DerivI cutOK idOK Ψ k A → DerivI cutOK idOK Ψ m (.up hkm A)
  | upL {Ψ : Ctx M} {k m l : M} {hkm : k ≤ m} {A : Prp k} {C : Prp l}
      (wf : (⟨m, .up hkm A⟩ ::ₘ Ψ) ≥ₘ l) (h : l ≤ k) :
      DerivI cutOK idOK (⟨k, A⟩ ::ₘ Ψ) l C → DerivI cutOK idOK (⟨m, .up hkm A⟩ ::ₘ Ψ) l C

variable {c i : Bool} {Ψ : Ctx M} {k : M} {C : Prp k}

/-- Every sequent with a `DerivI` derivation is well-formed. -/
theorem DerivI.wf (d : DerivI c i Ψ k C) : Ψ ≥ₘ k := by
  cases d <;> first | assumption | simp

/-- Forgetting the well-formedness annotations. -/
theorem DerivI.toDeriv (d : DerivI c i Ψ k C) : Deriv c i Ψ k C := by
  induction d with
  | idAtom n => exact .idAtom n
  | id hi A => exact .id hi A
  | cut hc _ h₁ h₂ _ _ ih₁ ih₂ => exact .cut hc h₁ h₂ ih₁ ih₂
  | weaken _ hW _ ih => exact .weaken hW ih
  | contract _ hC _ ih => exact .contract hC ih
  | plusR₁ _ _ ih => exact .plusR₁ ih
  | plusR₂ _ _ ih => exact .plusR₂ ih
  | plusL _ _ _ ih₁ ih₂ => exact .plusL ih₁ ih₂
  | zeroL _ => exact .zeroL
  | ampR _ _ _ ih₁ ih₂ => exact .ampR ih₁ ih₂
  | ampL₁ _ _ ih => exact .ampL₁ ih
  | ampL₂ _ _ ih => exact .ampL₂ ih
  | topR _ => exact .topR
  | tensorR _ _ _ ih₁ ih₂ => exact .tensorR ih₁ ih₂
  | tensorL _ _ ih => exact .tensorL ih
  | lolliR _ _ ih => exact .lolliR ih
  | lolliL _ h _ _ ih₁ ih₂ => exact .lolliL h ih₁ ih₂
  | oneR => exact .oneR
  | oneL _ _ ih => exact .oneL ih
  | downR _ h _ ih => exact .downR h ih
  | downL _ _ ih => exact .downL ih
  | upR _ _ ih => exact .upR ih
  | upL _ h _ ih => exact .upL h ih

/-- **Independence is preserved.** If the conclusion of an ADJᴱ derivation satisfies the
declaration of independence, then so does every sequent in it: the side conditions of
Figure 2.1 suffice. -/
theorem Deriv.toDerivI (d : Deriv c i Ψ k C) (wf : Ψ ≥ₘ k) : DerivI c i Ψ k C := by
  induction d with
  | idAtom n => exact .idAtom n
  | id hi A => exact .id hi A
  | cut hc h₁ h₂ _ _ ih₁ ih₂ =>
    simp only [Ctx.atLeast_add] at wf
    exact .cut hc (by simp [wf]) h₁ h₂ (ih₁ h₁) (ih₂ (by simp [h₂, wf.2]))
  | weaken hW _ ih =>
    exact .weaken wf hW (ih (Ctx.atLeast_cons.1 wf).2)
  | contract hC _ ih =>
    exact .contract wf hC (ih (by simp_all))
  | plusR₁ _ ih => exact .plusR₁ wf (ih wf)
  | plusR₂ _ ih => exact .plusR₂ wf (ih wf)
  | plusL _ _ ih₁ ih₂ => exact .plusL wf (ih₁ (by simp_all)) (ih₂ (by simp_all))
  | zeroL => exact .zeroL wf
  | ampR _ _ ih₁ ih₂ => exact .ampR wf (ih₁ wf) (ih₂ wf)
  | ampL₁ _ ih => exact .ampL₁ wf (ih (by simp_all))
  | ampL₂ _ ih => exact .ampL₂ wf (ih (by simp_all))
  | topR => exact .topR wf
  | tensorR _ _ ih₁ ih₂ =>
    simp only [Ctx.atLeast_add] at wf
    exact .tensorR (by simp [wf]) (ih₁ wf.1) (ih₂ wf.2)
  | tensorL _ ih => exact .tensorL wf (ih (by simp_all))
  | lolliR _ ih => exact .lolliR wf (ih (by simp_all))
  | lolliL h _ _ ih₁ ih₂ => exact .lolliL wf h (ih₁ h) (ih₂ (by simp_all))
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL wf (ih (Ctx.atLeast_cons.1 wf).2)
  | @downR _ m l hml _ h _ ih => exact .downR wf h (ih h)
  | @downL _ m l k hml _ _ _ ih =>
    simp only [Ctx.atLeast_cons] at wf
    exact .downL (by simp [wf]) (ih (by simp [wf.2, le_trans wf.1 hml]))
  | @upR _ k m hkm _ _ ih => exact .upR wf (ih (wf.trans hkm))
  | upL h _ ih =>
    simp only [Ctx.atLeast_cons] at wf
    exact .upL (by simp [wf]) h (ih (by simp [wf.2, h]))

/-- ADJᴱ derivability of a well-formed sequent coincides with derivability in which all
intermediate sequents are well-formed. -/
theorem deriv_iff_derivI : (Ψ ≥ₘ k ∧ Deriv c i Ψ k C) ↔ DerivI c i Ψ k C :=
  ⟨fun ⟨wf, d⟩ => d.toDerivI wf, fun d => ⟨d.wf, d.toDeriv⟩⟩

end AdjointLogic
