/-!
# Specifications and plans

An *attribute* is a variable of a specification, taken from any type `V` with
decidable equality. Specifications are flat: names are already unfolded.
-/

namespace SSP

/-- A subtask `[ins -> outs]`: compute `outs` when `ins` are given. -/
structure Subtask (V : Type) where
  ins : List V
  outs : List V
  deriving DecidableEq, Repr

/-- A relation `[x₁ -> y₁], ..., a, b -> c {method}`. It computes `outs` from
`ins`, given a program for each of its subtasks. -/
structure Rel (V : Type) where
  subs : List (Subtask V) := []
  ins : List V
  outs : List V
  method : String
  deriving DecidableEq, Repr

/-- A specification is a list of relations. -/
abbrev Spec (V : Type) := List (Rel V)

mutual
/-- A plan is a sequence of relation applications, last one outermost. -/
inductive Plan (V : Type) where
  | nil
  | snoc (init : Plan V) (r : Rel V) (bodies : Bodies V)

/-- One body for each subtask of a relation. `captures` lists the attributes
the body reads from outside, besides the inputs of its subtask. -/
inductive Bodies (V : Type) where
  | nil
  | cons (captures : List V) (body : Plan V) (rest : Bodies V)
end

deriving instance Repr for Plan, Bodies

instance {V : Type} : Inhabited (Plan V) := ⟨.nil⟩

end SSP
