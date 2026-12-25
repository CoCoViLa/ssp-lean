import SSP.Core.Syntax

/-!
# The plan checker

The checker follows a plan and keeps, for each known attribute, the list of
attributes its value depends on. These include what the bodies computed that the
value was made with. There are two rules for the body of a subtask:

* It may capture an outer attribute only if that attribute does not depend on an
  input of the subtask: such values have to be recomputed in the body.
* It may not use a value that it computes for a given attribute. A given value
  counts, whatever the relations say, so the body has to capture it.

The structural synthesis rules do not ask for this. In the rule (→ − −), the output
of a subtask may be computed without some of its inputs [MintsTyugu1982Justification, §3.3,
p. 223], so a body may use an outer value that was computed from another value
of the input.

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
-/

namespace SSP

variable {V : Type} [DecidableEq V]

/-- The known attributes, each with the attributes it depends on, itself
included. -/
abbrev Ctx (V : Type) := V → Option (List V)

namespace Ctx

/-- The context in which exactly the attributes `G` are given. -/
def init (G : List V) : Ctx V := fun v => if v ∈ G then some [v] else none

def knows (C : Ctx V) (v : V) : Bool := (C v).isSome

/-- What the attributes `vs` depend on. -/
def deps (C : Ctx V) (vs : List V) : List V := vs.flatMap fun v => (C v).getD []

/-- Add the attributes `outs`, which depend on `T`. Known attributes keep their
value. -/
def extend (C : Ctx V) (outs T : List V) : Ctx V := fun v =>
  match C v with
  | some D => some D
  | none => if v ∈ outs then some (v :: T) else none

/-- The context of a body with subtask inputs `X` and captures `K`. -/
def enter (C : Ctx V) (X K : List V) : Ctx V := fun v =>
  if v ∈ X then some [v] else if v ∈ K then C v else none

/-- `v` is known and does not depend on `X`. -/
def clean (C : Ctx V) (X : List V) (v : V) : Bool :=
  match C v with
  | some D => D.all fun d => d ∉ X
  | none => false

end Ctx

mutual
/-- The attributes that the steps of a plan compute, also in bodies. -/
def Plan.computes : Plan V → List V
  | .nil => []
  | .snoc p r bs => p.computes ++ (bs.computes ++ r.outs)

def Bodies.computes : Bodies V → List V
  | .nil => []
  | .cons _ p bs => p.computes ++ bs.computes
end

/-- The outer attributes read by the bodies of the subtasks `ss`. -/
def captured : Bodies V → List (Subtask V) → List V
  | .cons K _ bs, s :: ss => K.filter (· ∉ s.ins) ++ captured bs ss
  | _, _ => []

mutual
/-- The context after running a plan from `C`, or `none` if a step is not
allowed. `G` are the given attributes, known or not: in a body, the inputs of its
subtask and all that is given outside. One that is given but not known stays unknown
when a step computes it. -/
def check (S : Spec V) (G : List V) : Plan V → Ctx V → Option (Ctx V)
  | .nil, C => some C
  | .snoc p r bs, C =>
    match check S G p C with
    | none => none
    | some C' =>
      if r ∈ S ∧ r.ins.all C'.knows ∧ checkBodies S G bs r.subs C' then
        some (C'.extend (r.outs.filter (· ∉ G))
          (C'.deps (r.ins ++ captured bs r.subs) ++ bs.computes))
      else none

/-- There is one body for each subtask, and each computes its outputs from the
subtask's inputs and clean captures. -/
def checkBodies (S : Spec V) (G : List V) : Bodies V → List (Subtask V) → Ctx V → Bool
  | .nil, [], _ => true
  | .cons K p bs, s :: ss, C =>
    (K.all fun v => v ∈ s.ins || C.clean s.ins v) &&
    (match check S (s.ins ++ G) p (C.enter s.ins K) with
      | none => false
      | some D => s.outs.all D.knows) &&
    checkBodies S G bs ss C
  | _, _, _ => false
end

/-- `p` computes the attributes `goals` from the given attributes `G`. -/
def accepts (S : Spec V) (G goals : List V) (p : Plan V) : Bool :=
  match check S G p (Ctx.init G) with
  | none => false
  | some C => goals.all C.knows

end SSP
