import Lean.Elab.Command
import MathProject.ProofTheory.Adjoint.ADJE.Theorems

/-!
# Exhaustive Axiom Dependency Audit (`Classical.choice`)

1. `traceAxiom start target`: follows one dependency chain (including `inductive` constructors
   and opaque `module` proofs via `Lean.collectAxioms`) all the way to `target`.
2. `auditAxiomBoundary root target`: exhaustively traverses **every** `MathProject` constant
   reachable from `root` and reports **every** external (Core / Mathlib) constant on the
   boundary that introduces `target`, together with which `MathProject` declarations reference it
   and a full trace down to `target`.
-/

open Lean Elab Command

/-- All constants directly referenced in `n`'s type, value (including opaque proofs),
and constructors (if `n` is an `inductive` / `structure` / `class`). -/
private def directDeps (env : Environment) (n : Name) : Array Name := Id.run do
  match env.find? n with
  | none => return #[]
  | some info =>
    let mut deps := info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then
      deps := deps ++ v.getUsedConstants
    if let .inductInfo iv := info then
      deps := deps ++ iv.ctors.toArray
    return deps

/-- Returns `true` if `n` is defined in the current file or in any `MathProject.*` module. -/
private def isProjectConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some modName => modName.getRoot == `MathProject
    | none => false

/-- Follow a single dependency chain from `start` down to `target`. -/
private def traceChain (start target : Name) : CommandElabM (List Name) := do
  let env ← getEnv
  let hasTarget (n : Name) : CommandElabM Bool := do
    if n == target then return true
    let axs ← liftCoreM (Lean.collectAxioms n)
    return axs.contains target
  let mut visited : NameSet := {}
  let mut curr := start
  let mut path : List Name := [start]
  for _ in [0:100] do
    if curr == target then break
    visited := visited.insert curr
    let mut next : Option Name := none
    for d in directDeps env curr do
      if !visited.contains d && d != curr then
        if ← hasTarget d then
          next := some d
          break
    match next with
    | some d =>
      path := d :: path
      curr := d
    | none => break
  return path.reverse

/-- Strip compiler-generated suffixes (`._proof_*`, `.match_*`, `._f`, `._unary`, etc.)
so `called by:` lists readable user-level declarations. -/
private def prettyCaller (n : Name) : Name :=
  match n with
  | .str p s =>
    if s.startsWith "_proof_" || s.startsWith "match_" ||
        s.startsWith "_sparseCasesOn_" || s.startsWith "eq_" ||
        s == "_f" || s == "_unary" || s == "below" || s == "brecOn" || s == "go" then
      prettyCaller p
    else
      n
  | _ => n

private def formatCallers (callers : Array Name) (limit : Nat := 5) : String := Id.run do
  let mut uniq : Array Name := #[]
  for c in callers do
    let p := prettyCaller c
    if !uniq.contains p then
      uniq := uniq.push p
  let shown := uniq.toList.take limit |>.map (s!"    {·}")
  let extra := if uniq.size > limit then [s!"    ... (+{uniq.size - limit} more)"] else []
  "\n".intercalate (shown ++ extra)

/-- Exhaustively traverse all `MathProject` constants reachable from `root` and report
every external constant on the boundary that depends on `target`. -/
private def auditAxiomBoundary (root target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let hasTarget (n : Name) : CommandElabM Bool := do
    if n == target then return true
    let axs ← liftCoreM (Lean.collectAxioms n)
    return axs.contains target
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[root]
  let mut idx := 0
  let mut boundary : Std.HashMap Name (Array Name) := {}
  let mut extCache : Std.HashMap Name Bool := {}
  while h : idx < queue.size do
    let curr := queue[idx]
    idx := idx + 1
    if visited.contains curr then continue
    visited := visited.insert curr
    for d in directDeps env curr do
      if isProjectConst env d then
        if !visited.contains d then
          queue := queue.push d
      else
        let depOnTarget ← match extCache[d]? with
          | some b => pure b
          | none =>
            let b ← hasTarget d
            extCache := extCache.insert d b
            pure b
        if depOnTarget then
          let callers := boundary[d]?.getD #[]
          if !callers.contains curr then
            boundary := boundary.insert d (callers.push curr)
  let keys := boundary.toArray.map (·.1) |>.qsort Name.lt
  if keys.isEmpty then
    logInfo s!"[{root}] has NO boundary dependencies on {target}!"
    return
  let mut lines : Array String :=
    #[s!"[{root}] exhaustive boundary audit for {target} ({keys.size} external constant(s)):"]
  for ext in keys do
    let callers := boundary[ext]?.getD #[]
    let chain ← traceChain ext target
    lines := lines.push s!"\n• {ext}"
    lines := lines.push s!"  called by:\n{formatCallers callers}"
    lines := lines.push s!"  chain:\n    {"\n    → ".intercalate (chain.map toString)}"
  logInfo ("\n".intercalate lines.toList)

#eval auditAxiomBoundary ``ADJE.Cut_Elimination ``Classical.choice
#eval auditAxiomBoundary ``ADJE.DoI_Preservation ``Classical.choice
#eval auditAxiomBoundary ``ADJE.Identity_Expansion ``Classical.choice
#eval auditAxiomBoundary ``ADJE.Subformula_Property ``Classical.choice
