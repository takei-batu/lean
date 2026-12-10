import Lean.Elab.Command
import MathProject.ProofTheory.Adjoint.Basic_Multicut

/-!
# Heartbeat & Time Benchmarks for Pattern-Matching Strategies

Toggle any benchmark by changing `#bench` ↔ `#skip` on its `def`:
- `#bench` : measures both heartbeats and wall-clock time (ms).
- `#skip`  : skips elaborating the declaration completely (0 cost).

Ordered from lightest to heaviest (measured on skeleton with `sorry`):
1. `principal_cases_nested` : Two-stage `cases 𝒟` → `cases ℰ` (24,318 hb / 1,566 ms)
2. `principal_cases_flat`   : Flat `cases 𝒟` + `all_goals cases ℰ` (25,866 hb / 1,748 ms)
3. `principal_split`        : Per-connective helpers + 1-stage `match 𝒟` (58,373 hb / 2,236 ms)
4. `multicut_direct`        : Direct exhaustive `match 𝒟, ℰ`, 42 arms (149,640 hb / 5,756 ms)
5. `principal_two_stage`    : Two-stage `match 𝒟` → `match ℰ` (275,283 hb / 14,055 ms)
6. `principal_parallel`     : Parallel `match 𝒟, ℰ` with pruning (1,472,248 hb / 73,634 ms)
-/

open Formula Derivation
open scoped Multiset

section LocalOpKind

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {𝒜 𝒞 : MFormula M} {Γ : Multiset (MFormula M)}

private inductive OpKind where
| atom | imp | tensor | one | plus | zero | with_ | top | up | down | none
deriving DecidableEq

@[simp]
private def MFormula.opKind : MFormula M → OpKind
| ⟨_, .Atom (atom := _) _⟩ => .atom
| ⟨_, .Imp (imp := _) _ _⟩ => .imp
| ⟨_, .Tensor (tensor := _) _ _⟩ => .tensor
| ⟨_, .One (one := _)⟩ => .one
| ⟨_, .Plus (plus := _) _ _⟩ => .plus
| ⟨_, .Zero (zero := _)⟩ => .zero
| ⟨_, .With (with_ := _) _ _⟩ => .with_
| ⟨_, .Top (top := _)⟩ => .top
| ⟨_, .Up (up := _) _ _⟩ => .up
| ⟨_, .Down (down := _) _ _⟩ => .down

@[simp]
private def Derivation.leftOpKind : (Γ ⇒ 𝒞) → OpKind
| .Plus_L (plus := _) _ _ => .plus
| .Zero_L (zero := _) _ => .zero
| .With_L_1 (with_ := _) _ | .With_L_2 (with_ := _) _ => .with_
| .Tensor_L (tensor := _) _ => .tensor
| .One_L (one := _) _ => .one
| .Imp_L (imp := _) _ _ _ _ _ => .imp
| .Down_L (down := _) _ => .down
| .Up_L (up := _) _ _ => .up
| _ => .none

private lemma leftOpKind_of_actsOnCut {ℰ : Γ ⇒ 𝒞} (hL : ℰ.ruleKind = .left) (h : ℰ.actsOnCut 𝒜) :
  ℰ.leftOpKind = 𝒜.opKind := by
  cases ℰ <;>
  simp only [ruleKind, actsOnCut, leftPrincipal, Option.some.injEq, reduceCtorEq] at hL h <;>
  subst h <;> rfl

end LocalOpKind

namespace Benchmark

set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false

/-- Measure both heartbeats and elaboration time (ms) for a declaration. -/
local elab "#bench " cmd:command : command => do
  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  try
    Lean.Elab.Command.elabCommand
      (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in $cmd))
  finally
    let hb := ((← IO.getNumHeartbeats) - hb0) / 1000
    let ms := (← IO.monoMsNow) - t0
    Lean.logInfo s!"heartbeats: {hb} | time: {ms} ms"

/-- Skip a benchmark declaration without commenting it out. -/
local elab "#skip " _cmd:command : command => pure ()

variable {M : Type} [Preorder M] [HasSigma M] [HasOperator M]
variable {n : ℕ} {𝒜 𝒞 : MFormula M} {Γ₁ Γ₂ : Multiset (MFormula M)}

-- =============================================================================
-- 1. Flat `cases 𝒟` + `all_goals cases ℰ` (25,866 hb / 1,748 ms)
-- =============================================================================

#bench
def principal_cases_flat [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) 𝒜 + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  cases 𝒟 <;> try simp at h_D
  all_goals cases ℰ <;> try simp at h_E h_op
  case Plus_R_1.Plus_L => sorry
  case Plus_R_2.Plus_L => sorry
  case With_R.With_L_1 => sorry
  case With_R.With_L_2 => sorry
  case Tensor_R.Tensor_L => sorry
  case One_R.One_L => sorry
  case Imp_R.Imp_L => sorry
  case Down_R.Down_L => sorry
  case Up_R.Up_L => sorry

-- =============================================================================
-- 2. Two-stage `cases 𝒟` → `cases ℰ` (24,318 hb / 1,566 ms)
-- =============================================================================

#bench
def principal_cases_nested [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) 𝒜 + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  cases 𝒟 with
  | Plus_R_1 _ =>
    cases ℰ with
    | Plus_L _ _ => sorry
    | _ => simp at h_E h_op
  | Plus_R_2 _ =>
    cases ℰ with
    | Plus_L _ _ => sorry
    | _ => simp at h_E h_op
  | With_R _ _ =>
    cases ℰ with
    | With_L_1 _ => sorry
    | With_L_2 _ => sorry
    | _ => simp at h_E h_op
  | Top_R _ =>
    cases ℰ <;> simp at h_E h_op
  | Tensor_R _ _ _ _ =>
    cases ℰ with
    | Tensor_L _ => sorry
    | _ => simp at h_E h_op
  | One_R =>
    cases ℰ with
    | One_L _ => sorry
    | _ => simp at h_E h_op
  | Imp_R _ =>
    cases ℰ with
    | Imp_L _ _ _ _ _ => sorry
    | _ => simp at h_E h_op
  | Down_R _ _ =>
    cases ℰ with
    | Down_L _ => sorry
    | _ => simp at h_E h_op
  | Up_R _ =>
    cases ℰ with
    | Up_L _ _ => sorry
    | _ => simp at h_E h_op
  | _ => simp at h_D

-- =============================================================================
-- 3. Per-connective helpers + 1-stage `match 𝒟` dispatcher (58,373 hb / 2,236 ms)
-- =============================================================================

private def p_plus_1 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟' : Γ₁ ⇒ ⟨m, A⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, A.Plus B⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, A.Plus B⟩)
  (ih : CutIH (.Plus_R_1 (B := B) 𝒟') ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, A.Plus B⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .plus := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry

private def p_plus_2 {m : M} [plus : Allow (𝒪 m).plus] {A B : Formula m}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟' : Γ₁ ⇒ ⟨m, B⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, A.Plus B⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, A.Plus B⟩)
  (ih : CutIH (.Plus_R_2 (A := A) 𝒟') ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, A.Plus B⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .plus := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry

private def p_with {m : M} [with_ : Allow (𝒪 m).with_] {A B : Formula m}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟₁ : Γ₁ ⇒ ⟨m, A⟩) (𝒟₂ : Γ₁ ⇒ ⟨m, B⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, A.With B⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, A.With B⟩)
  (ih : CutIH (.With_R 𝒟₁ 𝒟₂) ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, A.With B⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .with_ := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with
  | .With_L_1 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .With_L_2 (with_ := _) (Γ := Δ) ℰ' => sorry

private def p_tensor {m : M} [tensor : Allow (𝒪 m).tensor] {A B : Formula m}
  {Φ₁ Φ₂ : Multiset (MFormula M)}
  (h_doi : Φ₁ + Φ₂ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟₁ : Φ₁ ⇒ ⟨m, A⟩) (𝒟₂ : Φ₂ ⇒ ⟨m, B⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, A.Tensor B⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, A.Tensor B⟩)
  (ih : CutIH (.Tensor_R Φ₁ Φ₂ 𝒟₁ 𝒟₂) ℰ) : (Φ₁ + Φ₂ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, A.Tensor B⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .tensor := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Tensor_L (tensor := _) (Γ := Δ) ℰ' => sorry

private def p_one {m : M} [one : Allow (𝒪 m).one]
  (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (ℰ : (Multiset.replicate (n + 1) ⟨m, Formula.One⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, Formula.One⟩)
  (ih : CutIH (.One_R (m := m)) ℰ) : (0 + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, Formula.One⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .one := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .One_L (one := _) (Γ := Δ) ℰ' => sorry

-- Add `#bench` above `p_imp` to measure a single per-connective helper:
private def p_imp [DecidableEq M] {m : M} [imp : Allow (𝒪 m).imp] {A B : Formula m}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟' : (⟨m, A⟩ ::ₘ Γ₁) ⇒ ⟨m, B⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, A.Imp B⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, A.Imp B⟩)
  (ih : CutIH (.Imp_R 𝒟') ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, A.Imp B⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .imp := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Imp_L (imp := _) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry

private def p_down {m l : M} [down : Allow (𝒪 m).down] {h : m ≤ l} {A : Formula l}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (h_side : Γ₁ ≥ₘ l) (𝒟' : Γ₁ ⇒ ⟨l, A⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, Down h A⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, Down h A⟩)
  (ih : CutIH (.Down_R (h := h) h_side 𝒟') ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, Down h A⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .down := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Down_L (down := _) (Γ := Δ) ℰ' => sorry

private def p_up {l m : M} [up : Allow (𝒪 m).up] {h : l ≤ m} {A : Formula l}
  (h_doi : Γ₁ ≥ₘ m) (h_mk : m ≥ 𝒞.1) (h_mu : n + 1 ∈ μ m)
  (𝒟' : Γ₁ ⇒ ⟨l, A⟩) (ℰ : (Multiset.replicate (n + 1) ⟨m, Up h A⟩ + Γ₂) ⇒ 𝒞)
  (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut ⟨m, Up h A⟩)
  (ih : CutIH (.Up_R (h := h) 𝒟') ℰ) : (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) ⟨m, Up h A⟩ + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = .up := leftOpKind_of_actsOnCut h_E h_cut
  match ℰ with | .Up_L (up := _) (Γ := Δ) h_side ℰ' => sorry

#bench
def principal_split [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  match 𝒟 with
  | .Plus_R_1 (plus := _) 𝒟' => exact p_plus_1 h_doi h_mk h_mu 𝒟' ℰ h_E h_cut ih
  | .Plus_R_2 (plus := _) 𝒟' => exact p_plus_2 h_doi h_mk h_mu 𝒟' ℰ h_E h_cut ih
  | .With_R (with_ := _) 𝒟₁ 𝒟₂ => exact p_with h_doi h_mk h_mu 𝒟₁ 𝒟₂ ℰ h_E h_cut ih
  | .Top_R (top := _) _ =>
    clear ih
    generalize hΓ' : Multiset.replicate (n + 1) _ + Γ₂ = Γ' at ℰ h_E h_cut
    have h_op := leftOpKind_of_actsOnCut h_E h_cut
    cases ℰ <;> simp at h_E h_op
  | .Tensor_R (tensor := _) Φ₁ Φ₂ 𝒟₁ 𝒟₂ => exact p_tensor h_doi h_mk h_mu 𝒟₁ 𝒟₂ ℰ h_E h_cut ih
  | .One_R (one := _) => exact p_one h_mk h_mu ℰ h_E h_cut ih
  | .Imp_R (imp := _) 𝒟' => exact p_imp h_doi h_mk h_mu 𝒟' ℰ h_E h_cut ih
  | .Down_R (down := _) h_side 𝒟' => exact p_down h_doi h_mk h_mu h_side 𝒟' ℰ h_E h_cut ih
  | .Up_R (up := _) 𝒟' => exact p_up h_doi h_mk h_mu 𝒟' ℰ h_E h_cut ih

-- =============================================================================
-- 4. Direct exhaustive `match 𝒟, ℰ` (`G3ip.lean` style, 149,640 hb / 5,756 ms)
-- =============================================================================

#bench
def multicut_direct [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) 𝒜 + Γ₂ = Γ' at ℰ ih
  match 𝒟, ℰ with
  -- 1. Identity (2 arms)
  | .Identity, _ => sorry
  | _, .Identity => sorry
  -- 2. Left commutative: `𝒟` is struct or left (11 arms)
  | .Weakening _ _, _ => sorry
  | .Contraction _ _, _ => sorry
  | .Plus_L (plus := _) _ _, _ => sorry
  | .Zero_L (zero := _) _, _ => sorry
  | .With_L_1 (with_ := _) _, _ => sorry
  | .With_L_2 (with_ := _) _, _ => sorry
  | .Tensor_L (tensor := _) _, _ => sorry
  | .One_L (one := _) _, _ => sorry
  | .Imp_L (imp := _) _ _ _ _ _, _ => sorry
  | .Down_L (down := _) _, _ => sorry
  | .Up_L (up := _) _ _, _ => sorry
  -- 3. Right commutative: `ℰ` is right (9 arms)
  | _, .Plus_R_1 (plus := _) _ => sorry
  | _, .Plus_R_2 (plus := _) _ => sorry
  | _, .With_R (with_ := _) _ _ => sorry
  | _, .Top_R (top := _) _ => sorry
  | _, .Tensor_R (tensor := _) _ _ _ _ => sorry
  | _, .One_R (one := _) => sorry
  | _, .Imp_R (imp := _) _ => sorry
  | _, .Down_R (down := _) _ _ => sorry
  | _, .Up_R (up := _) _ => sorry
  -- 4. Structural in `ℰ` (2 arms)
  | _, .Weakening _ _ => sorry
  | _, .Contraction _ _ => sorry
  -- 5. Principal pairs: matching right in `𝒟` × left in `ℰ` (9 arms)
  | .Plus_R_1 (plus := _) _, .Plus_L (plus := _) _ _ => sorry
  | .Plus_R_2 (plus := _) _, .Plus_L (plus := _) _ _ => sorry
  | .With_R (with_ := _) _ _, .With_L_1 (with_ := _) _ => sorry
  | .With_R (with_ := _) _ _, .With_L_2 (with_ := _) _ => sorry
  | .Tensor_R (tensor := _) _ _ _ _, .Tensor_L (tensor := _) _ => sorry
  | .One_R (one := _), .One_L (one := _) _ => sorry
  | .Imp_R (imp := _) _, .Imp_L (imp := _) _ _ _ _ _ => sorry
  | .Down_R (down := _) _ _, .Down_L (down := _) _ => sorry
  | .Up_R (up := _) _, .Up_L (up := _) _ _ => sorry
  -- 6. Remaining mismatched right in `𝒟` × left in `ℰ` (9 arms)
  | _, .Plus_L (plus := _) _ _ => sorry
  | _, .Zero_L (zero := _) _ => sorry
  | _, .With_L_1 (with_ := _) _ => sorry
  | _, .With_L_2 (with_ := _) _ => sorry
  | _, .Tensor_L (tensor := _) _ => sorry
  | _, .One_L (one := _) _ => sorry
  | _, .Imp_L (imp := _) _ _ _ _ _ => sorry
  | _, .Down_L (down := _) _ => sorry
  | _, .Up_L (up := _) _ _ => sorry

-- =============================================================================
-- 5. Two-stage `match 𝒟` → `match ℰ` (275,283 hb / 14,055 ms)
-- =============================================================================

#bench
def principal_two_stage [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) 𝒜 + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  match 𝒟 with
  | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂ =>
    match ℰ with
    | .With_L_1 (with_ := _) (Γ := Δ) ℰ' => sorry
    | .With_L_2 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .Top_R (m := m) (top := _) Δ =>
    cases ℰ <;> simp at h_E h_op
  | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ 𝒟₁ 𝒟₂ =>
    match ℰ with | .Tensor_L (tensor := _) (Γ := Δ) ℰ' => sorry
  | .One_R (m := m) (one := _) =>
    match ℰ with | .One_L (one := _) (Γ := Δ) ℰ' => sorry
  | .Imp_R (m := m) (imp := _) (A := A) (B := B) 𝒟' =>
    match ℰ with | .Imp_L (imp := _) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry
  | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side 𝒟' =>
    match ℰ with | .Down_L (down := _) (Γ := Δ) ℰ' => sorry
  | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) 𝒟' =>
    match ℰ with | .Up_L (up := _) (Γ := Δ) h_side ℰ' => sorry

-- =============================================================================
-- 6. Parallel `match 𝒟, ℰ` with missing-case pruning (1,472,248 hb / 73,634 ms)
-- =============================================================================

#bench
def principal_parallel [DecidableEq M]
  (h_doi : Γ₁ ≥ₘ 𝒜.1) (h_mk : 𝒜.1 ≥ 𝒞.1) (h_mu : n + 1 ∈ μ 𝒜.1)
  (𝒟 : Γ₁ ⇒ 𝒜) (ℰ : (Multiset.replicate (n + 1) 𝒜 + Γ₂) ⇒ 𝒞)
  (h_D : 𝒟.ruleKind = .right) (h_E : ℰ.ruleKind = .left) (h_cut : ℰ.actsOnCut 𝒜)
  (ih : CutIH 𝒟 ℰ) :
  (Γ₁ + Γ₂) ⇒ 𝒞 := by
  generalize hΓ' : Multiset.replicate (n + 1) 𝒜 + Γ₂ = Γ' at ℰ h_E h_cut ih
  have h_op : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut h_E h_cut
  match 𝒟, ℰ with
  | .Plus_R_1 (m := m) (plus := _) (A := A) (B := B) 𝒟',
    .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .Plus_R_2 (m := m) (plus := _) (A := A) (B := B) 𝒟',
    .Plus_L (plus := _) (Γ := Δ) ℰ₁ ℰ₂ => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂,
    .With_L_1 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .With_R (m := m) (with_ := _) (A := A) (B := B) 𝒟₁ 𝒟₂,
    .With_L_2 (with_ := _) (Γ := Δ) ℰ' => sorry
  | .Top_R (m := m) (top := _) Δ, ℰ' =>
    cases ℰ' <;> simp at h_E h_op
  | .Tensor_R (m := m) (tensor := _) (A := A) (B := B) Φ₁ Φ₂ 𝒟₁ 𝒟₂,
    .Tensor_L (tensor := _) (Γ := Δ) ℰ' => sorry
  | .One_R (m := m) (one := _),
    .One_L (one := _) (Γ := Δ) ℰ' => sorry
  | .Imp_R (m := m) (imp := _) (A := A) (B := B) 𝒟',
    .Imp_L (imp := _) Φ₁ Φ₂ h₁ ℰ₁ ℰ₂ => sorry
  | .Down_R (m := m) (l := l) (down := _) (h := h) (A := A) h_side 𝒟',
    .Down_L (down := _) (Γ := Δ) ℰ' => sorry
  | .Up_R (l := l) (m := m) (up := _) (h := h) (A := A) 𝒟',
    .Up_L (up := _) (Γ := Δ) h_side ℰ' => sorry

end Benchmark
