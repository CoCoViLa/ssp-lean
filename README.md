# ssp-lean

Structural Synthesis of Programs (SSP) with subtasks, formalized in
[Lean 4](https://lean-lang.org/).

SSP builds a program from a specification of what can be computed from what.
A relation `a, b -> c {f}` says that `f` computes `c` from `a` and `b`. A
relation `[x -> y], a -> b {g}` has a *subtask*: `g` also needs a program that
computes `y` from `x`, and the planner has to build it. This is the method
behind [CoCoViLa](https://github.com/CoCoViLa/CoCoViLa).

## What is proved

For every specification, set of given attributes and goals:

| Theorem | Statement |
|---|---|
| `accepts_sound` | The goals of a plan that the checker accepts are derivable. |
| `accepts_runs` | An accepted plan runs to the end and never reads an attribute without a value, if the methods return results. |
| `accepts_correct` | An accepted plan computes the values the relations demand. |
| `accepts_agree` | So any two accepted plans give the same goals the same values. |
| `solve_accepts` | The checker accepts every plan that the search finds. |
| `solve_complete` | The search finds a plan whenever the goals are derivable. It always ends and has no depth or repetition limit. |
| `derivable_iff_accepted` | Recomputing (below) does not make any problem unsolvable. |
| `Refutes.not_derives`, `exists_refutes` | A goal that cannot be computed has a certificate, and a certificate is always right. |
| `derives_iff_entails` | The rules derive exactly what intuitionistic logic derives from the specification. |
| `entails_iff_derives` | Any question of intuitionistic propositional logic can be written as a specification, so the search decides this logic. |

`accepts_correct` and `accepts_agree` are about specifications that have a
*model* (`IsModel` in `SSP/Meta/Meaning.lean`): valuations that satisfy the
relations. `SSPTest/Recompute.lean` gives one for a small example.

### Recomputing

In `[x -> y]` the attribute `x` may already have a value outside. The body must
then compute again everything that depends on `x`. A plan lists what each body
captures from outside, and the checker rejects a capture that depends on an
input of the subtask. Without this rule a plan can be logically valid and still
compute the wrong value ([CoCoViLa#144](https://github.com/CoCoViLa/CoCoViLa/issues/144)).

## What is not covered

- CoCoViLa's Java planner and code generator. The aim is to check its plans, not
  to prove its code.
- Unfolding of classes, aliases and equations. Attributes are flat names.
- Independent subtasks, `[Ctx |- x -> y]`.
- What the methods do: they are arbitrary functions.
- Speed. The search is written to be proved, and the problem is
  PSPACE-complete.

## Layout

- `SSP/Core/`: specifications, derivability, plan checker, evaluator
- `SSP/Search.lean`: the search
- `SSP/Meta/`: the proofs
- `SSP/Logic/`: the relation to intuitionistic propositional logic
- `SSPTest/`: examples, plans that must be rejected, and the axioms used
- `docs/design.md`: why it is defined this way
- `papers/`: what this is based on

## Building

With Docker, and nothing else installed:

```bash
./docker/lake build --wfail   # checks all proofs; the first run builds the image
./docker/lake test            # examples and axioms
```

With [elan](https://github.com/leanprover/elan) installed, use `lake` directly.
There are no dependencies besides Lean.
