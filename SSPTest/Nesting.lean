import SSP

/-!
# The same subtask nested in itself

    [x -> y] -> b {r};  [u -> v], x -> w {s};  b -> v;  w -> y;  u -> y;

`b` can be computed only by using `r` inside `s` inside `r`.

That one relation may be needed several times in a branch is noted in
[MatskinTyugu2001, §3.5.3, p. 11] and [Grigorenko2010, §6.5.3, p. 77].

## References

* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
-/

namespace SSPTest.Nesting

open SSP

inductive A | x | y | u | v | w | b
  deriving DecidableEq, Repr

open A

def S : Spec A := [
  { subs := [⟨[x], [y]⟩], ins := [], outs := [b], method := "r" },
  { subs := [⟨[u], [v]⟩], ins := [x], outs := [w], method := "s" },
  { ins := [b], outs := [v], method := "id" },
  { ins := [w], outs := [y], method := "id" },
  { ins := [u], outs := [y], method := "id" }]

def I : Interp A Nat := fun rel fs as =>
  match rel.method, fs, as with
  | "r", [f], [] => (f [1]).map (·.map (· + 1))
  | "s", [f], [a] => (f [2]).map (·.map (· + a))
  | "id", [], [a] => some [a]
  | _, _, _ => none

#guard ((solve S [] [b]).bind fun p => (eval I p (Store.init [] fun _ => 0)).bind (· b)) = some 5
#guard ((solve S [] [b]).map (accepts S [] [b])) = some true

/-- Without `u -> y` there is no plan, and three worlds show it. -/
def S' : Spec A := S.take 4

#guard (solve S' [] [b]).isNone

theorem no_plan : ¬ Derives S' [] b :=
  Refutes.not_derives (Ws := [[], [x], [x, u]]) (by decide)

end SSPTest.Nesting
