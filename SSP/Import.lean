import Lean.Data.Json
import SSP.Fast
import SSP.Meta.Contexts
import SSP.Meta.Countermodel

/-!
# Plans of other planners

Reads problems with plans from JSON and checks them. This part is not proved. A
mistake in it can make the checker judge another plan than the one in the file,
so it does as little as possible: the verdict itself comes from `Fast.Checked.add`.

    { "name": "...",
      "problems": [{
        "name": "...",
        "attributes": ["a.x", ...],
        "relations": [{ "method": "...", "inputs": [0], "outputs": [1],
                        "subtasks": [{ "inputs": [2], "outputs": [3] }],
                        "independent": [1] }],
        "given": [0],
        "goals": [1],
        "missed": [2],
        "plan": [{ "relation": 0, "bodies": [[...]] }] }] }

Attributes and relations are referred to by their positions. A step has one body
for each subtask of its relation, and a body is a list of steps. `goals` is what
the plan is said to compute, and `missed` is what the planner could not solve.

An independent subtask is a problem of its own, in the same file: its inputs are
`given`, and `independent` of a relation has the positions of these problems. Each such problem is a context, as the
file does not say which of them belong to the same class. Its `plan` is `null` if no
plan in the file uses it.
-/

namespace SSP.Import

open Lean (Json)

structure Problem where
  name : String
  /-- The name of its context. -/
  ctx : String
  attributes : Array String
  spec : Spec Nat
  given : List Nat
  goals : List Nat
  /-- Goals the planner did not solve. -/
  missed : List Nat
  /-- Whether the file has a plan. -/
  planned : Bool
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

/-- The attributes `key` of a problem. -/
def idsOf (key : String) (j : Json) : Except String (List Nat) := do
  ids (← (← j.getObjVal? "attributes").getArr?).size (← j.getObjVal? key)

/-- The problem at position `i` as an independent subtask. -/
def readIndep (problems : Array Json) (i : Nat) : Except String (IndepSubtask Nat) := do
  let some j := problems[i]? | throw s!"there is no problem {i}"
  return {
    ctx := toString i
    ins := ← idsOf "given" j
    outs := (← idsOf "goals" j) ++ (← idsOf "missed" j) }

def readRel (problems : Array Json) (n : Nat) (j : Json) : Except String (Rel Nat) := do
  let subs ← (← (← j.getObjVal? "subtasks").getArr?).mapM fun s => do
    return { ins := ← ids n (← s.getObjVal? "inputs"), outs := ← ids n (← s.getObjVal? "outputs") }
  let indep : List Nat ← Lean.fromJson? (← j.getObjVal? "independent")
  return {
    indep := ← indep.mapM (readIndep problems)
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

def readProblem (problems : Array Json) (i : Nat) (j : Json) : Except String Problem := do
  let attributes ← (Lean.fromJson? (← j.getObjVal? "attributes") : Except String (Array String))
  let n := attributes.size
  let rels ← (← (← j.getObjVal? "relations").getArr?).mapM (readRel problems n)
  let given ← idsOf "given" j
  let plan ← j.getObjVal? "plan"
  let f ← if plan.isNull then pure { own := {} } else readSteps rels given plan
  return {
    name := ← (← j.getObjVal? "name").getStr?
    ctx := toString i
    attributes, given
    spec := rels.toList
    goals := ← idsOf "goals" j
    missed := ← idsOf "missed" j
    planned := !plan.isNull
    plan := f.plan
    steps := f.steps
    overwritten := f.overwritten.eraseDups }

/-- The problems of a file. -/
def read (text : String) : Except String (Array Problem) := do
  let ps ← (← (← Json.parse text).getObjVal? "problems").getArr?
  let ps ← ps.mapIdxM (readProblem ps)
  for P in ps do
    -- Such a problem is not reported, so it must be an independent subtask.
    unless P.planned || ps.any (·.spec.any (·.indep.any (·.ctx = P.ctx))) do
      throw s!"no plan for {P.name}"
  return ps

/-- Each problem has a context of its own. -/
def system (ps : Array Problem) : System Nat := (ps.map fun P => (P.ctx, P.spec)).toList

/-- What the plan of `P` is said to solve. -/
def Problem.claim (P : Problem) : IndepSubtask Nat :=
  { ctx := P.ctx, ins := P.given, outs := P.goals }

/-- The program made of the plans in the file: plans are added until no more is
accepted. The theorems about programs hold for it (`SSP/Meta/Contexts.lean`), so
they hold for the plan of `P` if the program solves `P.claim`. -/
partial def program (ps : Array Problem) (P : Fast.Checked (system ps) := ⟨[], rfl⟩) :
    Fast.Checked (system ps) :=
  let P' := ps.foldl (init := P) fun P p =>
    if !p.planned || p.claim ∈ P.1.solved then P else P.add p.claim p.plan
  if P'.1.length = P.1.length then P else program ps P'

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
def derivable (L : System Nat) (C : String) (G : List Nat) (g : Nat) :
    Decidable (DerivesIn L C G g) :=
  -- One set of attributes is mostly enough to refute a goal, and is quick to check.
  let w := (optimistic (L.spec C) (.ofList G)).toList
  if h : Refutes (L.spec C) G g [w] then .isFalse fun hd => h.not_derives hd.derives
  else inferInstance

def canCompute (ps : Array Problem) (P : Problem) (g : Nat) : Bool :=
  @decide _ (derivable (system ps) P.ctx P.given g)

/-! ## Reasons -/

def Problem.names (P : Problem) (vs : List Nat) : String :=
  ", ".intercalate (vs.map fun v => P.attributes[v]?.getD (toString v))

def describe (ps : Array Problem) (P : Problem) (r : Rel Nat) : String :=
  let indep := r.indep.filterMap fun c => (ps.find? (·.ctx = c.ctx)).map fun Q =>
    s!"[|- {Q.names c.ins} -> {Q.names c.outs}]"
  let subs := r.subs.map fun s => s!"[{P.names s.ins} -> {P.names s.outs}]"
  let left := ", ".intercalate (indep ++ subs ++ if r.ins.isEmpty then [] else [P.names r.ins])
  s!"{left} -> {P.names r.outs} \{{r.method}}"

/-- Why the attributes `vs` cannot be used. `G` is the set of the given attributes. -/
def Problem.noValue (P : Problem) (G : Nat) (vs : List Nat) : String :=
  match vs.filter G.testBit with
  | [] => s!"no value for {P.names vs}"
  | given => s!"uses a value computed for {P.names given}, which is given outside"

mutual
/-- The context after the plan, or why it is rejected. `T` are the independent subtasks
that are solved, `G` is the set of the given attributes. -/
def explain (ps : Array Problem) (T : List (IndepSubtask Nat)) (P : Problem) (G : Nat) :
    Plan Nat → Fast.Ctx → Except String Fast.Ctx
  | .nil, F => .ok F
  | .snoc p r bs, F => do
    let F ← explain ps T P G p F
    unless r.indep ⊆ T do
      throw s!"{describe ps P r}: no accepted plan for an independent subtask"
    let unknown := r.ins.filter (!F.contains ·)
    unless unknown.isEmpty do
      throw s!"{describe ps P r}: {P.noValue G unknown}"
    explainBodies ps T P G r bs r.subs F
    return Fast.extend F (Fast.deps F (r.ins ++ captured bs r.subs) ||| Fast.mask bs.computes)
      (r.outs.filter (!G.testBit ·))

def explainBodies (ps : Array Problem) (T : List (IndepSubtask Nat)) (P : Problem)
    (G : Nat) (r : Rel Nat) :
    Bodies Nat → List (Subtask Nat) → Fast.Ctx → Except String Unit
  | .cons K p bs, s :: ss, F => do
    let place := s!"{describe ps P r}, subtask [{P.names s.ins} -> {P.names s.outs}]"
    let unknown := K.filter fun v => v ∉ s.ins && !F.contains v
    unless unknown.isEmpty do
      throw s!"{place}: no value for {P.names unknown}"
    let stale := K.filter fun v => v ∉ s.ins && !Fast.clean F (Fast.mask s.ins) v
    unless stale.isEmpty do
      throw s!"{place}: uses the outer value of {P.names stale}, which depends on an input of the subtask"
    let G' := Fast.mask s.ins ||| G
    let D ← explain ps T P G' p (Fast.enter F K s.ins)
    let missing := s.outs.filter (!D.contains ·)
    unless missing.isEmpty do
      throw s!"{place}: {P.noValue G' missing}"
    explainBodies ps T P G r bs ss F
  | _, _, _ => return
end

/-- Why the plan is rejected. -/
def Problem.reason (ps : Array Problem) (T : List (IndepSubtask Nat)) (P : Problem) : String :=
  match explain ps T P (Fast.mask P.given) P.plan (Fast.init P.given) with
  | .error e => e
  | .ok F => s!"goals not computed: {P.names (P.goals.filter (!F.contains ·))}"

end SSP.Import
