import SSP.Import

open SSP.Import

/-- Seconds to search for a goal that the planner did not solve. -/
def searchTime : Nat := 10

def missed (ps : Array Problem) (P : Problem) (g : Nat) : IO String := do
  -- A thread of its own: a search that ran out of time keeps its thread.
  let search := Task.spawn (prio := .dedicated) fun _ => canCompute ps P g
  for _ in [0 : searchTime * 100] do
    if ← IO.hasFinished search then
      return if search.get then "but it can be computed" else "and it cannot be computed"
    IO.sleep 10
  return s!"not decided in {searchTime} s whether it can be computed"

/-- Checks the plans in the given files. The exit code is 1 if one is rejected,
and 2 if a file cannot be read. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: ssp-check FILE..."
    return 2
  let mut accepted := 0
  let mut rejected := 0
  let mut unread := 0
  for file in args do
    let text ← (IO.FS.readFile file).toBaseIO
    match text.mapError toString >>= read with
    | .error e =>
      IO.println s!"unreadable {file}: {e}"
      unread := unread + 1
    | .ok problems =>
      let solved := (program problems).1.solved
      for P in problems do
        unless P.planned do
          IO.println s!"no plan {P.name}, an independent subtask that is not used"
          continue
        let size := s!"{P.steps} steps, {P.spec.length} relations"
        if P.claim ∈ solved then
          IO.println s!"accepted {P.name} ({size})"
          accepted := accepted + 1
          unless P.overwritten.isEmpty do
            IO.println s!"  computed again in the same body: {P.names P.overwritten}"
        else
          IO.println s!"rejected {P.name} ({size})\n  {P.reason problems solved}"
          rejected := rejected + 1
        for g in P.missed do
          IO.println s!"  goal not solved, {← missed problems P g}: {P.names [g]}"
  IO.println s!"{accepted} accepted, {rejected} rejected, {unread} unreadable"
  (← IO.getStdout).flush
  -- Ends searches that are still running.
  IO.Process.exit (if unread > 0 then 2 else if rejected > 0 then 1 else 0)
