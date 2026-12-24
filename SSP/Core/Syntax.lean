/-!
# Specifications and plans

An *attribute* is a variable of a specification, taken from any type `V` with
decidable equality. Specifications are flat: names are already unfolded.

## References

* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
-/

namespace SSP

/-- A subtask `[ins -> outs]`: compute `outs` when `ins` are given.
[Grigorenko2010, §4.4, p. 39] -/
structure Subtask (V : Type) where
  ins : List V
  outs : List V
  deriving DecidableEq, Repr

/-- An independent subtask `[ctx |- ins -> outs]`: compute `outs` from `ins` alone,
with the relations of the context `ctx` [MatskinTyugu2001, §5.2, p. 18],
[Grigorenko2010, §6.4, p. 75]. -/
structure IndepSubtask (V : Type) extends Subtask V where
  ctx : String
  deriving DecidableEq, Repr

/-- A relation `[x₁ -> y₁], ..., a, b -> c {method}`. It computes `outs` from
`ins`, given a program for each of its subtasks.

Without subtasks this is a simple attribute dependency
[Grigorenko2010, Def. 4.2], with subtasks a higher-order one [Def. 4.8]. In
[MintsTyugu1982Justification, §3.2, p. 222] these are unconditional and
conditional computability statements, with one output each.

`indep` lists the independent subtasks. They do not depend on what is known, so
nothing here looks at them, except `SSP/Contexts.lean`: there, a relation can be
used once they are solved. -/
structure Rel (V : Type) where
  indep : List (IndepSubtask V) := []
  subs : List (Subtask V) := []
  ins : List V
  outs : List V
  method : String
  deriving DecidableEq, Repr

/-- A specification is a list of relations: an attribute model
[Grigorenko2010, Def. 4.3 and 4.10]. -/
abbrev Spec (V : Type) := List (Rel V)

mutual
/-- A plan is a sequence of relation applications, last one outermost: the
algorithm of [Grigorenko2010, Def. 4.7], with a plan for each subtask. -/
inductive Plan (V : Type) where
  | nil
  | snoc (init : Plan V) (r : Rel V) (bodies : Bodies V)

/-- One body for each subtask of a relation. `captures` lists the attributes
the body reads from outside, besides the inputs of its subtask. This list is
an addition to the cited definitions; see `SSP/Core/Checker.lean`. -/
inductive Bodies (V : Type) where
  | nil
  | cons (captures : List V) (body : Plan V) (rest : Bodies V)
end

deriving instance Repr for Plan, Bodies

instance {V : Type} : Inhabited (Plan V) := ⟨.nil⟩

end SSP
