import Lean.Elab.Command

/-!
# Benchmark Utilities (`#bench`, `#skip`)

Shared command elaborators for measuring per-declaration heartbeats and wall-clock time.
-/

/-- Measure both heartbeats and elaboration time (ms) for a declaration. -/
elab "#bench " cmd:command : command => do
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
elab "#skip " _cmd:command : command => pure ()
