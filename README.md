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
relations. `SSPTest/Recompute.lean` gives one for a small example.

### Recomputing

In `[x -> y]` the attribute `x` may already have a value outside. The body must
then compute again everything that depends on `x`. A plan lists what each body
captures from outside, and the checker rejects a capture that depends on an
input of the subtask. Without this rule a plan can be logically valid and still
compute the wrong value ([CoCoViLa#144](https://github.com/CoCoViLa/CoCoViLa/issues/144)).

## What is not covered

- CoCoViLa's Java planner and code generator. Its plans can be checked (below),
  its code is not proved.
- Unfolding of classes, aliases and equations. Attributes are flat names.
- Independent subtasks, `[Ctx |- x -> y]`. In exported plans, each one is checked
  as a problem of its own.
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

An accepted plan computes the right values if the specification has a model, so
if no two relations give an attribute different values. A generated program
overwrites values, while an attribute here keeps its first one. `ssp-check` lists
the attributes that a plan computes more than once in the same body, as the
result then depends on the methods.

## Layout

- `SSP/Core/`: specifications, derivability, plan checker, evaluator
- `SSP/Search.lean`: the search
- `SSP/Meta/`: the proofs
- `SSP/Fast.lean`: a faster checker, proved equal to the one in `Core`
- `SSP/Import.lean`, `Main.lean`: `ssp-check`, for plans exported from CoCoViLa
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
