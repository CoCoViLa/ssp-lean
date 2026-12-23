import SSP.Import

/-!
# Plans exported from CoCoViLa

The files in `plans/` were made with the Java planner. `issue-144.json` is the
example of `SSPTest/Recompute.lean`.
-/

namespace SSPTest.Import

open SSP.Import

/-- For each problem: whether the plan is accepted, or why not, and for each goal
the planner did not solve, whether it can be computed. -/
def verdicts (text : String) : Except String (List (String × List Bool)) := do
  return (← read text).map fun P =>
    (if P.accepted then "accepted" else P.reason, P.missed.map P.canCompute)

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

/-- Without the last step, the plan no longer computes its goal. -/
def shortened : Except String (List (String × List Bool)) := do
  return (← read subtasks).map fun P =>
    let P := { P with plan := match P.plan with | .snoc p _ _ => p | .nil => .nil }
    (if P.accepted then "accepted" else P.reason, [])

/-- info: Except.ok [("goals not computed: _ctx.b", []), ("goals not computed: u.q", [])] -/
#guard_msgs in #eval shortened

/-- info: Except.error "there is no attribute [7]" -/
#guard_msgs in #eval verdicts "{\"problems\": [{\"name\": \"\", \"attributes\": [\"a\"],
  \"relations\": [], \"given\": [7], \"goals\": [], \"missed\": [], \"plan\": []}]}"

end SSPTest.Import
