import SSP.Import

/-!
# Plans exported from CoCoViLa

The files in `plans/` were made with the Java planner. `issue-144.json` is the
example of `SSPTest/Recompute.lean`.
-/

namespace SSPTest.Import

open SSP.Import

/-- For each problem with a plan: whether the plan is accepted, or why not, and for
each goal the planner did not solve, whether it can be computed. -/
def verdictsOf (ps : Array Problem) : List (String × List Bool) :=
  let solved := (program ps).1.solved
  (ps.toList.filter (·.planned)).map fun P =>
    (if P.claim ∈ solved then "accepted" else P.reason ps solved, P.missed.map (canCompute ps P))

def verdicts (text : String) : Except String (List (String × List Bool)) :=
  return verdictsOf (← read text)

def issue144 := include_str "plans/issue-144.json"
def subtasks := include_str "plans/subtasks.json"
def kripke := include_str "plans/kripke-c2x2.json"

/-- info: Except.ok [("[s.x -> s.y] -> s.r {s: at10}, subtask [s.x -> s.y]: uses the outer value of s.y, which depends on an input of the subtask",
  [])] -/
#guard_msgs in #eval verdicts issue144

-- The first problem is the context of an independent subtask.
/-- info: Except.ok [("accepted", []), ("accepted", [])] -/
#guard_msgs in #eval verdicts subtasks

-- The plan is right, but the planner missed a goal that can be computed.
/-- info: Except.ok [("accepted", [true])] -/
#guard_msgs in #eval verdicts kripke

/-- The example with the last step of the plan of problem `i` left out. -/
def shortened (i : Nat) : Except String (List (String × List Bool)) :=
  return verdictsOf <| (← read subtasks).modify i fun P =>
    { P with plan := match P.plan with | .snoc p _ _ => p | .nil => .nil }

/-- info: Except.ok [("accepted", []), ("goals not computed: u.q", [])] -/
#guard_msgs in #eval shortened 1

-- Without a plan for the independent subtask, the relation that needs it cannot be used.
/-- info: Except.ok [("goals not computed: _ctx.b", []),
 ("[|- _ctx.a -> _ctx.b] -> u.r {u: m}: no accepted plan for an independent subtask", [])] -/
#guard_msgs in #eval shortened 0

-- `a -> w`, `w -> b`, `[a -> b] -> r`, with `w` given: the body computes `w` again.
/-- info: Except.ok [("w -> b {g}: uses a value computed for w, which is given outside", [])] -/
#guard_msgs in #eval verdicts "{\"problems\": [{\"name\": \"\", \"attributes\": [\"a\", \"w\", \"b\", \"r\"],
  \"relations\": [
    {\"method\": \"f\", \"inputs\": [0], \"outputs\": [1], \"subtasks\": [], \"independent\": []},
    {\"method\": \"g\", \"inputs\": [1], \"outputs\": [2], \"subtasks\": [], \"independent\": []},
    {\"method\": \"m\", \"inputs\": [], \"outputs\": [3], \"subtasks\": [{\"inputs\": [0], \"outputs\": [2]}],
     \"independent\": []}],
  \"given\": [1], \"goals\": [3], \"missed\": [],
  \"plan\": [{\"relation\": 2, \"bodies\": [[{\"relation\": 0, \"bodies\": []}, {\"relation\": 1, \"bodies\": []}]]}]}]}"

-- An older export: it does not say which relation needs the independent subtask.
/-- info: Except.error "property not found: independent" -/
#guard_msgs in #eval verdicts (subtasks.replace ",\"independent\":[0]" "")

-- Only an independent subtask can be without a plan.
/-- info: Except.error "no plan for main" -/
#guard_msgs in #eval verdicts "{\"problems\": [{\"name\": \"main\", \"attributes\": [\"a\"],
  \"relations\": [], \"given\": [], \"goals\": [], \"missed\": [0], \"plan\": null}]}"

/-- info: Except.error "there is no attribute [7]" -/
#guard_msgs in #eval verdicts "{\"problems\": [{\"name\": \"\", \"attributes\": [\"a\"],
  \"relations\": [], \"given\": [7], \"goals\": [], \"missed\": [], \"plan\": []}]}"

end SSPTest.Import
