import Lean.Data.Json
import SSP.Fast
import SSP.Meta.SearchComplete
import SSP.Meta.Countermodel

/-!
# Plans of other planners

Reads problems with plans from JSON and checks them. This part is not proved. A
mistake in it can make the checker judge another plan than the one in the file,
so it does as little as possible: the verdict itself comes from `Fast.accepts`.

    { "name": "...",
      "problems": [{
        "name": "...",
        "attributes": ["a.x", ...],
        "relations": [{ "method": "...", "inputs": [0], "outputs": [1],
                        "subtasks": [{ "inputs": [2], "outputs": [3] }] }],
        "given": [0],
        "goals": [1],
        "missed": [2],
        "plan": [{ "relation": 0, "bodies": [[...]] }] }] }

Attributes and relations are referred to by their positions. A step has one body
for each subtask of its relation, and a body is a list of steps. `goals` is what
the plan is said to compute, and `missed` is what the planner could not solve.
-/

namespace SSP.Import

open Lean (Json)

structure Problem where
  name : String
  attributes : Array String
  spec : Spec Nat
  given : List Nat
  goals : List Nat
  /-- Goals the planner did not solve. -/
  missed : List Nat
  plan : Plan Nat
  /-- Steps, including those of bodies. -/
  steps : Nat
  /-- Attributes that a step computes although they have a value in the same body. -/
  overwritten : List Nat

/-- What is known about the steps read so far, of one body. -/
structure Frame where
  plan : Plan Nat := .nil
  /-- Attributes with a value set in this body, or given to it. -/
  own : Std.HashSet Nat
  /-- Attributes read from outside. -/
  captures : List Nat := []
  steps : Nat := 0
  overwritten : List Nat := []

def Frame.read (f : Frame) (vs : List Nat) : Frame :=
  { f with captures := vs.foldl (init := f.captures) fun K v =>
      if f.own.contains v || K.contains v then K else v :: K }

def ids (n : Nat) (j : Json) : Except String (List Nat) := do
  let a ← (Lean.fromJson? j : Except String (Array Nat))
  if a.any (· ≥ n) then throw s!"there is no attribute {a.toList.filter (· ≥ n)}"
  return a.toList

def readRel (n : Nat) (j : Json) : Except String (Rel Nat) := do
  let subs ← (← (← j.getObjVal? "subtasks").getArr?).mapM fun s => do
    return { ins := ← ids n (← s.getObjVal? "inputs"), outs := ← ids n (← s.getObjVal? "outputs") }
  return {
    subs := subs.toList
    ins := ← ids n (← j.getObjVal? "inputs")
    outs := ← ids n (← j.getObjVal? "outputs")
    method := ← (← j.getObjVal? "method").getStr? }

/-- Reads the steps of a plan or a body that starts with the attributes `own`.
The file does not say what a body captures: it is what the body reads before
computing it. -/
partial def readSteps (rels : Array (Rel Nat)) (own : List Nat) (j : Json) :
    Except String Frame := do
  let mut f : Frame := { own := .ofList own }
  for step in ← j.getArr? do
    let i ← (← step.getObjVal? "relation").getNat?
    let some r := rels[i]? | throw s!"there is no relation {i}"
    let bodies ← (← step.getObjVal? "bodies").getArr?
    if bodies.size ≠ r.subs.length then
      throw s!"{r.method}: {bodies.size} bodies for {r.subs.length} subtasks"
    f := f.read r.ins
    let mut read : List (List Nat × Plan Nat) := []
    for (s, body) in r.subs.zip bodies.toList do
      let b := (← readSteps rels s.ins body).read s.outs
      read := (b.captures, b.plan) :: read
      f := { f.read b.captures with
        steps := f.steps + b.steps, overwritten := b.overwritten ++ f.overwritten }
    let bs := read.foldl (init := Bodies.nil) fun bs (K, p) => .cons K p bs
    f := { f with
      plan := .snoc f.plan r bs
      own := f.own.insertMany r.outs
      steps := f.steps + 1
      overwritten := r.outs.filter (fun v => f.own.contains v || f.captures.contains v)
        ++ f.overwritten }
  return f

def readProblem (j : Json) : Except String Problem := do
  let attributes ← (Lean.fromJson? (← j.getObjVal? "attributes") : Except String (Array String))
  let n := attributes.size
  let rels ← (← (← j.getObjVal? "relations").getArr?).mapM (readRel n)
  let given ← ids n (← j.getObjVal? "given")
  let f ← readSteps rels given (← j.getObjVal? "plan")
  return {
    name := ← (← j.getObjVal? "name").getStr?
    attributes, given
    spec := rels.toList
    goals := ← ids n (← j.getObjVal? "goals")
    missed := ← ids n (← j.getObjVal? "missed")
    plan := f.plan
    steps := f.steps
    overwritten := f.overwritten.eraseDups }

/-- The problems of a file. -/
def read (text : String) : Except String (List Problem) := do
  let ps ← (← (← Json.parse text).getObjVal? "problems").getArr?
  return (← ps.mapM readProblem).toList

/-- The verdict: `accepts_sound`, `accepts_runs` and `accepts_correct` hold for
the plan if this is `true` (see `Fast.accepts_eq`). -/
def Problem.accepted (P : Problem) : Bool := Fast.accepts P.spec P.given P.goals P.plan

/-! ## Goals the planner did not solve -/

/-- Everything that could be computed if each subtask with an input that is not
in `w` were solvable. -/
partial def optimistic (S : Spec Nat) (w : Std.HashSet Nat) : Std.HashSet Nat :=
  let w' := S.foldl (init := w) fun w r =>
    if r.ins.all w.contains && r.subs.all fun s => !s.ins.all w.contains || s.outs.all w.contains
    then w.insertMany r.outs else w
  if w'.size = w.size then w else optimistic S w'

/-- Whether `g` can be computed, with the proof of the answer. The search can
take exponential time. -/
def derivable (S : Spec Nat) (G : List Nat) (g : Nat) : Decidable (Derives S G g) :=
  -- One set of attributes is mostly enough to refute a goal, and is quick to check.
  let w := (optimistic S (.ofList G)).toList
  if h : Refutes S G g [w] then .isFalse h.not_derives else inferInstance

def Problem.canCompute (P : Problem) (g : Nat) : Bool :=
  @decide _ (derivable P.spec P.given g)

/-! ## Reasons -/

def Problem.names (P : Problem) (vs : List Nat) : String :=
  ", ".intercalate (vs.map fun v => P.attributes[v]?.getD (toString v))

def describe (P : Problem) (r : Rel Nat) : String :=
  let subs := r.subs.map fun s => s!"[{P.names s.ins} -> {P.names s.outs}]"
  let left := ", ".intercalate (subs ++ if r.ins.isEmpty then [] else [P.names r.ins])
  s!"{left} -> {P.names r.outs} \{{r.method}}"

mutual
/-- The context after the plan, or why it is rejected. -/
def explain (P : Problem) : Plan Nat → Fast.Ctx → Except String Fast.Ctx
  | .nil, F => .ok F
  | .snoc p r bs, F => do
    let F ← explain P p F
    let unknown := r.ins.filter (!F.contains ·)
    unless unknown.isEmpty do
      throw s!"{describe P r}: no value for {P.names unknown}"
    explainBodies P r bs r.subs F
    return Fast.extend F (Fast.deps F (r.ins ++ captured bs r.subs)) r.outs

def explainBodies (P : Problem) (r : Rel Nat) :
    Bodies Nat → List (Subtask Nat) → Fast.Ctx → Except String Unit
  | .cons K p bs, s :: ss, F => do
    let place := s!"{describe P r}, subtask [{P.names s.ins} -> {P.names s.outs}]"
    let unknown := K.filter fun v => v ∉ s.ins && !F.contains v
    unless unknown.isEmpty do
      throw s!"{place}: no value for {P.names unknown}"
    let stale := K.filter fun v => v ∉ s.ins && !Fast.clean F (Fast.mask s.ins) v
    unless stale.isEmpty do
      throw s!"{place}: uses the outer value of {P.names stale}, which depends on an input of the subtask"
    discard <| explain P p (Fast.enter F K s.ins)
    explainBodies P r bs ss F
  | _, _, _ => return
end

/-- Why the plan is rejected. -/
def Problem.reason (P : Problem) : String :=
  match explain P P.plan (Fast.init P.given) with
  | .error e => e
  | .ok F => s!"goals not computed: {P.names (P.goals.filter (!F.contains ·))}"

end SSP.Import
