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
| `Fast.accepts_eq` | The fast checker, used for exported plans, gives the same answers. |
| `derives_iff_entails` | The rules derive exactly what intuitionistic logic derives from the specification. |
| `entails_iff_derives` | Any question of intuitionistic propositional logic can be written as a specification, so the search decides this logic. |

`accepts_correct` and `accepts_agree` are about specifications that have a
*model* (`IsModel` in `SSP/Meta/Meaning.lean`): valuations that satisfy the
relations. A given value counts even if a relation computes another one, so the input
of a subtask can differ from the value that a relation gives it outside.
`SSPTest/Recompute.lean` has two small examples.

### Independent subtasks

A subtask `[C |- x -> y]` is solved with the relations of the class `C` alone, from
`x` alone. A program consists of the plans of such subtasks and the plan of the main
problem, which is a subtask of the main class. A class may refer to itself.

| Theorem | Statement |
|---|---|
| `ok_sound` | What an accepted program solves is derivable. |
| `ok_runs` | It runs to the end, if the methods return results. |
| `ok_correct`, `ok_agree` | It computes the values the relations demand, so any two accepted programs agree. |
| `System.solve_ok`, `System.solve_complete` | The checker accepts what the search finds, and the search finds a program whenever there is one. |
| `System.solve_nodup` | The search plans each subtask once. |
| `solvable_iff_s4` | Without dependent subtasks, a problem is solvable exactly if it follows in the modal logic S4, with `[C \|- x -> y]` read as `□(x → y)`. |
| `solvable_iff_total` | S5 gives the same answer. |

### Recomputing

In `[x -> y]` the attribute `x` may already have a value outside. The body must
then compute again everything that depends on `x`. A plan lists what each body
captures from outside, and the checker rejects a capture that depends on an
input of the subtask. Without this rule a plan can be logically valid and still
compute the wrong value ([CoCoViLa#144](https://github.com/CoCoViLa/CoCoViLa/issues/144)).

A body may also not use a value that it computes for a given attribute: the given one
counts. So a value depends on everything that was computed for it, also in bodies.

## What is not covered

- CoCoViLa's Java planner and code generator. Its plans can be checked (below),
  its code is not proved.
- Unfolding of classes, aliases and equations. Attributes are flat names.
- The logic of specifications that have both kinds of subtasks: `derives_iff_entails`
  is about dependent ones, `solvable_iff_s4` about independent ones.
- Updating a value, such as `state, x -> state, y`. CoCoViLa's packages use this
  for the state of a simulation, and the generated program overwrites `state`.
  Here an attribute keeps its first value, so `accepts_correct` says nothing
  about the updated one.
- Reading plans from JSON, `SSP/Import.lean`.
- What the methods do: they are arbitrary functions.
- Speed. The search is written to be proved, and the problem is
  PSPACE-complete.

## Checking CoCoViLa's plans

`ssp-check` reads plans made by the Java planner and judges them with the proved
checker. It also tells whether the goals that the planner did not solve can be
computed at all:

```bash
./docker/lake build
.lake/build/bin/ssp-check SSPTest/plans/*.json
```

The files come from CoCoViLa's `PlanExportTest`:

```bash
./mvnw test -Dtest=PlanExportTest -Dcocovila.packages=PACKAGES -Dcocovila.plans=OUT
```

An independent subtask is a problem of its own in the file. The plan that uses it is
accepted only if the plan of the subtask is.

An accepted plan computes the right values if the specification has a model, so
if no two relations give an attribute different values. A generated program
overwrites values, while an attribute here keeps its first one. `ssp-check` lists
the attributes that a plan computes more than once in the same body, as the
result then depends on the methods.

`ssp-run` runs plans of random specifications and compares the values with those of the
generated programs, which CoCoViLa's `RandomPlansTest` can add to its files:

```bash
./mvnw test -Dtest=RandomPlansTest -Dcocovila.plans=OUT -Dcocovila.run=true
.lake/build/bin/ssp-run OUT/*.json
```

## Layout

- `SSP/Core/`: specifications, derivability, plan checker, evaluator
- `SSP/Search.lean`: the search
- `SSP/Contexts.lean`: independent subtasks: derivability, checker, evaluator, search
- `SSP/Meta/`: the proofs
- `SSP/Fast.lean`: a faster checker, proved equal to the one in `Core`
- `SSP/Import.lean`, `Main.lean`: `ssp-check`, for plans exported from CoCoViLa
- `Run.lean`: `ssp-run`, which compares plans with the generated programs
- `SSP/Logic/`: the relation to intuitionistic propositional logic and to S4
- `SSPTest/`: examples, plans that must be rejected, and the axioms used
- `docs/design.md`: why it is defined this way
- `papers/`: what this is based on
- `report/`: a report on this work, in LaTeX; `./report/build` makes `report/out/main.pdf`

## Building

With Docker, and nothing else installed:

```bash
./docker/lake build --wfail   # checks all proofs; the first run builds the image
./docker/lake test            # examples and axioms
```

With [elan](https://github.com/leanprover/elan) installed, use `lake` directly.
There are no dependencies besides Lean.
