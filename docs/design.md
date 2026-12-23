# Design

## Goal

A checked definition of what SSP with subtasks means, a plan checker that can
judge plans of other planners, and proofs that both are right.

## Choices

**Derivability is separate from plans.** `Derives` is the logic: what can be
computed at all. Plans are programs, and more is asked of them than of a proof.
A logically valid plan can compute the wrong value, because logic does not say
which of two values of the same attribute a body uses.

**Bodies list what they capture.** Each body of a plan has an explicit list of
the attributes it reads from outside. The checker keeps, for each known
attribute, what it depends on, and rejects a capture that depends on an input of
the subtask. The dependence also goes through bodies of earlier subtasks.

**Known attributes are never overwritten.** An attribute gets its value from the
first relation that computes it. `accepts_agree` is the reason why the choice
does not matter when the specification has a model.

**A model is a family of valuations**, one set for each set of given attributes.
One valuation is not enough: in a body, the inputs of a subtask take other values
than outside. A method of a relation with subtasks has to be right only for
functions that are right in the valuations of the body.

**The search has no limits to set.** A subtask whose inputs are all given already
needs no nested search, as the plan so far computes the same. Any other subtask
adds a given attribute, and there are finitely many. This bounds the nesting.

**No dependencies.** Only Lean itself, so that a new Lean version is easy to
follow and the checker stays small.

## Next steps

1. Export specifications and plans from CoCoViLa, and run the checker on the
   plans for real schemes.
2. Independent subtasks.
3. Compare the definitions with the papers in `papers/`, which are the authority
   where they differ, except for recomputing.
