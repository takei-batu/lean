import Lean.Elab.Command
import MathProject.ProofTheory.Adjoint.ADJE.MulticutDefs

/-!
# Heartbeat & Time Benchmarks: `cases` vs `match` (Single / Sequential / Parallel)

Compares 6 strategies for splitting ADJE derivations (all bodies `exact ()`):

1. `cases_single` : single `cases 𝒟` (`𝒟.ruleKind = .left`, 9 arms) — 2,005 hb /    157 ms
2. `match_single` : single `match 𝒟` (`𝒟.ruleKind = .left`, 9 arms) — 23,557 hb /  1,070 ms
3. `cases_seq`    : `cases 𝒟 with` → `cases ℰ with` (sequential, 9 pairs) — 15,553 hb /  1,316 ms
4. `cases_par`    : `cases 𝒟` + `all_goals cases ℰ` (parallel, 9 pairs) — 14,923 hb /  1,236 ms
5. `match_seq`    : `match 𝒟 with` → `match ℰ with` (sequential, 9 pairs) — 166,713 hb /  8,423 ms
6. `match_par`    : `match 𝒟, ℰ with` (parallel 21×21, 9 pairs) — 686,934 hb / 29,018 ms

Toggle any benchmark by switching `#bench` ↔ `#skip`.
-/

open ADJE
open Formula Derivation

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
private def ADJE.Derivation.leftOpKind : (Γ ⇒ 𝒞) → OpKind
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
variable {𝒜 𝒞 : MFormula M} {Γ Δ : Multiset (MFormula M)}

-- =============================================================================
-- 1. `cases` single (`𝒟` only, `ruleKind = .left`)
-- =============================================================================

#bench
def cases_single
  (𝒟 : Γ ⇒ 𝒜) (hD : 𝒟.ruleKind = .left) :
  Unit := by
  cases 𝒟 <;> try simp only [ruleKind, reduceCtorEq] at hD
  case Plus_L => exact ()
  case Zero_L => exact ()
  case With_L_1 => exact ()
  case With_L_2 => exact ()
  case Tensor_L => exact ()
  case One_L => exact ()
  case Imp_L => exact ()
  case Down_L => exact ()
  case Up_L => exact ()

-- =============================================================================
-- 2. `match` single (`𝒟` only, `ruleKind = .left`)
-- =============================================================================

#bench
def match_single
  (𝒟 : Γ ⇒ 𝒜) (hD : 𝒟.ruleKind = .left) :
  Unit := by
  match 𝒟 with
  | .Plus_L (plus := _) _ _ => exact ()
  | .Zero_L (zero := _) _ => exact ()
  | .With_L_1 (with_ := _) _ => exact ()
  | .With_L_2 (with_ := _) _ => exact ()
  | .Tensor_L (tensor := _) _ => exact ()
  | .One_L (one := _) _ => exact ()
  | .Imp_L (imp := _) _ _ _ _ _ => exact ()
  | .Down_L (down := _) _ => exact ()
  | .Up_L (up := _) _ _ => exact ()

-- =============================================================================
-- 3. `cases` sequential (`𝒟` → `ℰ`)
-- =============================================================================

#bench
def cases_seq
  (𝒟 : Γ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .right) (hE : ℰ.ruleKind = .left) (hCut : ℰ.actsOnCut 𝒜) :
  Unit := by
  have hOp : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut hE hCut
  cases 𝒟 with
  | Plus_R_1 _ =>
    cases ℰ with
    | Plus_L _ _ => exact ()
    | _ => simp at hE hOp
  | Plus_R_2 _ =>
    cases ℰ with
    | Plus_L _ _ => exact ()
    | _ => simp at hE hOp
  | With_R _ _ =>
    cases ℰ with
    | With_L_1 _ => exact ()
    | With_L_2 _ => exact ()
    | _ => simp at hE hOp
  | Top_R _ =>
    cases ℰ <;> simp at hE hOp
  | Tensor_R _ _ _ _ =>
    cases ℰ with
    | Tensor_L _ => exact ()
    | _ => simp at hE hOp
  | One_R =>
    cases ℰ with
    | One_L _ => exact ()
    | _ => simp at hE hOp
  | Imp_R _ =>
    cases ℰ with
    | Imp_L _ _ _ _ _ => exact ()
    | _ => simp at hE hOp
  | Down_R _ _ =>
    cases ℰ with
    | Down_L _ => exact ()
    | _ => simp at hE hOp
  | Up_R _ =>
    cases ℰ with
    | Up_L _ _ => exact ()
    | _ => simp at hE hOp
  | _ => simp at hD

-- =============================================================================
-- 4. `cases` parallel (`cases 𝒟` + `all_goals cases ℰ`)
-- =============================================================================

#bench
def cases_par
  (𝒟 : Γ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .right) (hE : ℰ.ruleKind = .left) (hCut : ℰ.actsOnCut 𝒜) :
  Unit := by
  have hOp : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut hE hCut
  cases 𝒟 <;> try simp at hD
  all_goals cases ℰ <;> try simp at hE hOp
  case Plus_R_1.Plus_L => exact ()
  case Plus_R_2.Plus_L => exact ()
  case With_R.With_L_1 => exact ()
  case With_R.With_L_2 => exact ()
  case Tensor_R.Tensor_L => exact ()
  case One_R.One_L => exact ()
  case Imp_R.Imp_L => exact ()
  case Down_R.Down_L => exact ()
  case Up_R.Up_L => exact ()

-- =============================================================================
-- 5. `match` sequential (`𝒟` → `ℰ`)
-- =============================================================================

#bench
def match_seq
  (𝒟 : Γ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .right) (hE : ℰ.ruleKind = .left) (hCut : ℰ.actsOnCut 𝒜) :
  Unit := by
  have hOp : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut hE hCut
  match 𝒟 with
  | .Plus_R_1 (plus := _) _ =>
    match ℰ with | .Plus_L (plus := _) _ _ => exact ()
  | .Plus_R_2 (plus := _) _ =>
    match ℰ with | .Plus_L (plus := _) _ _ => exact ()
  | .With_R (with_ := _) _ _ =>
    match ℰ with
    | .With_L_1 (with_ := _) _ => exact ()
    | .With_L_2 (with_ := _) _ => exact ()
  | .Top_R (top := _) _ =>
    cases ℰ <;> simp at hE hOp
  | .Tensor_R (tensor := _) _ _ _ _ =>
    match ℰ with | .Tensor_L (tensor := _) _ => exact ()
  | .One_R (one := _) =>
    match ℰ with | .One_L (one := _) _ => exact ()
  | .Imp_R (imp := _) _ =>
    match ℰ with | .Imp_L (imp := _) _ _ _ _ _ => exact ()
  | .Down_R (down := _) _ _ =>
    match ℰ with | .Down_L (down := _) _ => exact ()
  | .Up_R (up := _) _ =>
    match ℰ with | .Up_L (up := _) _ _ => exact ()

-- =============================================================================
-- 6. `match` parallel (`match 𝒟, ℰ`)
-- =============================================================================

#bench
def match_par
  (𝒟 : Γ ⇒ 𝒜) (ℰ : Δ ⇒ 𝒞)
  (hD : 𝒟.ruleKind = .right) (hE : ℰ.ruleKind = .left) (hCut : ℰ.actsOnCut 𝒜) :
  Unit := by
  have hOp : ℰ.leftOpKind = 𝒜.opKind := leftOpKind_of_actsOnCut hE hCut
  match 𝒟, ℰ with
  | .Plus_R_1 (plus := _) _,       .Plus_L (plus := _) _ _ => exact ()
  | .Plus_R_2 (plus := _) _,       .Plus_L (plus := _) _ _ => exact ()
  | .With_R (with_ := _) _ _,      .With_L_1 (with_ := _) _ => exact ()
  | .With_R (with_ := _) _ _,      .With_L_2 (with_ := _) _ => exact ()
  | .Top_R (top := _) _,           ℰ' => cases ℰ' <;> simp at hE hOp
  | .Tensor_R (tensor := _) _ _ _ _, .Tensor_L (tensor := _) _ => exact ()
  | .One_R (one := _),             .One_L (one := _) _ => exact ()
  | .Imp_R (imp := _) _,           .Imp_L (imp := _) _ _ _ _ _ => exact ()
  | .Down_R (down := _) _ _,       .Down_L (down := _) _ => exact ()
  | .Up_R (up := _) _,             .Up_L (up := _) _ _ => exact ()

end Benchmark
