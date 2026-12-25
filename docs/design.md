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

**A given value counts.** The inputs of a subtask are given in its body, whatever the
relations compute for them. Otherwise a specification with `-> x {3}` and `[x -> y]`
would have no model unless the method calls its subtask with 3 only. It follows that a
body has to use what is given, also outside: with `a -> w`, `w -> b` and `[a -> b]`, a
body that computes `w` from `a` and one that uses a given `w` differ, and only the second
is accepted. And if a body computed `w` for a value, this value depends on `w`, as it
would be another one with `w` given.

**Known attributes are never overwritten.** An attribute gets its value from the
first relation that computes it. `accepts_agree` is the reason why the choice
does not matter when the specification has a model.

**A model is a family of valuations**, one set for each set of given attributes.
One valuation is not enough: in a body, the inputs of a subtask take other values
than outside. A method of a relation with subtasks has to be right only for
functions that are right in the valuations of the body. A relation says nothing about
its outputs that are given.

**The search has no limits to set.** A subtask whose inputs are all given already
needs no nested search, as the plan so far computes the same. Any other subtask
adds a given attribute, and there are finitely many. This bounds the nesting.

**An independent subtask is solved before it is used.** `[C |- x -> y]` takes nothing
from outside, so its program is a fixed function, and once it is solved, the relation
that needs it is an ordinary one. So `Core` has only a field for these subtasks and
ignores it, and `Contexts` leaves out the relations whose independent subtasks are not
solved. All theorems about plans are used as they are.

**The main problem is an independent subtask too**, in the context of the main class.
A program is a list of solved subtasks, in which a plan can use only what was solved
before. This rules out circular solutions, although contexts may refer to each other in
any way.

**No dependencies.** Only Lean itself, so that a new Lean version is easy to
follow and the checker stays small.

**Two checkers.** The one in `Core` is written to be proved: its contexts are
functions, and its dependency lists can grow exponentially. `Fast` uses hash maps
and bit sets, and `Fast.accepts_eq` proves that both always agree.

**The planner says what a plan does, the checker decides if it is so.** Exported
plans don't list captures, so a body captures what it reads before computing it.
In an export, an alias is replaced by its elements, as it has no value of its own
in a generated program. A component's default that the scheme overrides is left
out, as otherwise the specification would contradict itself and have no model.

## Next steps

1. Compare the definitions with the papers in `papers/`, which are the authority
   where they differ, except for recomputing.
2. Compare `solvable_iff_s4` with Mints 1984, which is missing in `papers/`.
