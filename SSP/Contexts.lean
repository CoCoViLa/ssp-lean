import SSP.Core.Eval
import SSP.Search

/-!
# Independent subtasks

An independent subtask `[C |- x -> y]` is solved with the relations of the context
`C` alone, from `x` alone: nothing computed outside can be used
[MatskinTyugu2001, §5.2, p. 18]. So its program does not depend on where it is used.
It is planned once, and every method that needs it gets the same function.

A problem is an independent subtask itself: compute the goals from the given
attributes in the context of the main class. So there is only one kind of problem,
and a program is a list of solved ones.

[MatskinTyugu2001] also describes a weaker notion, that of the PRIZ system, where
the bodies can use what is computed at the top level.

## References

* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
-/

namespace SSP

variable {V α : Type}

/-- Contexts with their names: the classes of a package. Each has attributes of its own. -/
abbrev System (V : Type) := List (String × Spec V)

/-- The relations of a context. -/
def System.spec (L : System V) (C : String) : Spec V := (L.lookup C).getD []

/-- `DerivesIn L C Γ v` says that `v` is computable from `Γ` in the context `C`.
This is `Derives` with one more premise: the independent subtasks of a relation are
solvable in their contexts, from their inputs alone. Contexts may refer to each
other, or to themselves, in any way. -/
inductive DerivesIn (L : System V) : String → List V → V → Prop
  | given {C : String} {Γ : List V} {v : V} : v ∈ Γ → DerivesIn L C Γ v
  | rel {C : String} {Γ : List V} {r : Rel V} {b : V} :
      r ∈ L.spec C →
      (∀ a ∈ r.ins, DerivesIn L C Γ a) →
      (∀ s ∈ r.subs, ∀ y ∈ s.outs, DerivesIn L C (s.ins ++ Γ) y) →
      (∀ c ∈ r.indep, ∀ y ∈ c.outs, DerivesIn L c.ctx c.ins y) →
      b ∈ r.outs →
      DerivesIn L C Γ b

/-- The subtask `c` can be solved. -/
def System.Solvable (L : System V) (c : IndepSubtask V) : Prop :=
  ∀ y ∈ c.outs, DerivesIn L c.ctx c.ins y

/-- Solved independent subtasks with their plans, last one first. A plan can use
the subtasks solved before it. -/
abbrev Program (V : Type) := List (IndepSubtask V × Plan V)

/-- The subtasks that a program solves. -/
def Program.solved (P : Program V) : List (IndepSubtask V) := P.map (·.1)

variable [DecidableEq V]

/-- The relations of `C` whose independent subtasks are solved. -/
def System.usable (L : System V) (T : List (IndepSubtask V)) (C : String) : Spec V :=
  (L.spec C).filter fun r => r.indep ⊆ T

/-- The checker for programs: the checker for plans accepts each plan, with the
relations that can be used at that point. -/
def Program.ok (L : System V) : Program V → Bool
  | [] => true
  | (c, p) :: P => accepts (L.usable (Program.solved P) c.ctx) c.ins c.outs p && Program.ok L P

/-! ## Running a program -/

/-- The methods that realize the relations of each context: classes can have different
methods with the same name. A method gets the functions for its independent subtasks,
then those for its other subtasks, then its inputs. -/
abbrev Methods (V α : Type) := String → Rel V → List (Fn α) → List (Fn α) → Fn α

/-- The function computed by the plan `p` for `s`, which starts from its inputs alone. -/
def Plan.fn (I : Interp V α) (s : Subtask V) (p : Plan V) : Fn α := fun as =>
  match eval I p (Store.enter (fun _ => none) s.ins [] as) with
  | none => none
  | some σ => σ.read s.outs

/-- The function that the program has for the subtask `c`. -/
def Program.fn (I : Methods V α) : Program V → IndepSubtask V → Fn α
  | [], _ => fun _ => none
  | (c', p) :: P, c =>
    if c = c' then p.fn (fun r => I c.ctx r (r.indep.map (Program.fn I P))) c.toSubtask
    else Program.fn I P c

/-! ## Search -/

/-- All independent subtasks that occur in the contexts. -/
def System.indep (L : System V) : List (IndepSubtask V) :=
  L.flatMap fun C => C.2.flatMap (·.indep)

/-- Solve `c` with the subtasks solved so far. -/
def System.trySolve (L : System V) (P : Program V) (c : IndepSubtask V) : Option (Plan V) :=
  SSP.solve (L.usable P.solved c.ctx) c.ins c.outs

/-- The first subtask that is not solved yet, but can be. -/
def System.next (L : System V) (P : Program V) :
    List (IndepSubtask V) → Option (IndepSubtask V × Plan V)
  | [] => none
  | c :: cs =>
    if c ∈ P.solved then L.next P cs
    else match L.trySolve P c with
      | some p => some (c, p)
      | none => L.next P cs

def System.loop (L : System V) : Nat → Program V → Program V
  | 0, P => P
  | n + 1, P =>
    match L.next P L.indep with
    | none => P
    | some e => L.loop n (e :: P)

/-- All independent subtasks that can be solved, each with one plan. -/
def System.solveAll (L : System V) : Program V := L.loop L.indep.length []

/-- A program that solves `c`, if there is one. -/
def System.solve (L : System V) (c : IndepSubtask V) : Option (Program V) :=
  if c ∈ L.solveAll.solved then some L.solveAll
  else match L.trySolve L.solveAll c with
    | none => none
    | some p => some ((c, p) :: L.solveAll)

end SSP
