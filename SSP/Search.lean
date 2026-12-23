import SSP.Core.Checker

/-!
# Plan search

The search applies relations until nothing new can be computed. For a subtask
`[X -> Y]` there are two cases.

* `X` contains something that is not given. Then the body is searched for with
  `X` given as well, so the set of given attributes grows. This bounds the
  nesting, so no depth or repetition limit is needed.
* All of `X` is given. Then the body can compute what the plan so far computes,
  and the plan so far is used as the body.

Bodies capture only given attributes and recompute everything else.

Applying what can be applied until nothing changes is value propagation
[Grigorenko2010, Algorithm 4.1, p. 36], and searching for the bodies of subtasks
is Algorithm 4.2 [p. 41]. The planner described there forbids to repeat a subtask
in a branch, or needs a limit on the depth [§6.5, p. 77]. The two cases above
replace both.

Like there, more may be computed than the goals need. Removing such steps
[§4.6], [MatskinTyugu2001, §3.5.2, p. 11] is not done here.

## References

* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSP

variable {V : Type} [DecidableEq V]

/-- The attributes that a specification can compute or give to a body. -/
def Spec.atoms (S : Spec V) : List V :=
  S.flatMap fun r => r.outs ++ r.subs.flatMap (·.ins)

/-- The attributes of `U` that are not in `Γ`. -/
def missing (U Γ : List V) : Nat := (U.filter fun u => !decide (u ∈ Γ)).length

/-- What the search has computed, and how. -/
structure Found (V : Type) where
  known : List V
  plan : Plan V

/-- What a body for a subtask with inputs `X` can compute. -/
def bodyFor (sub : List V → Found V) (G : List V) (st : Found V) (X : List V) : Found V :=
  if X ⊆ G then st else sub (X ++ G)

def bodiesFor (sub : List V → Found V) (G : List V) (st : Found V) :
    List (Subtask V) → Option (Bodies V)
  | [] => some .nil
  | s :: ss =>
    if s.outs ⊆ (bodyFor sub G st s.ins).known then
      match bodiesFor sub G st ss with
      | none => none
      | some bs => some (.cons G (bodyFor sub G st s.ins).plan bs)
    else none

/-- The bodies for `r`, if it can be applied and gives something new: its inputs
are known, its subtasks are solvable and some output is not known yet
[Grigorenko2010, §4.5, p. 40], [MatskinTyugu2001, §3.5.3, p. 11]. -/
def applicable (sub : List V → Found V) (G : List V) (st : Found V) (r : Rel V) :
    Option (Bodies V) :=
  if r.outs ⊆ st.known then none
  else if r.ins ⊆ st.known then bodiesFor sub G st r.subs
  else none

/-- The first relation that can be applied, with its bodies. -/
def next (sub : List V → Found V) (G : List V) (st : Found V) : Spec V → Option (Rel V × Bodies V)
  | [] => none
  | r :: rs =>
    match applicable sub G st r with
    | some bs => some (r, bs)
    | none => next sub G st rs

def loop (S : Spec V) (sub : List V → Found V) (G : List V) : Nat → Found V → Found V
  | 0, st => st
  | k + 1, st =>
    match next sub G st S with
    | none => st
    | some (r, bs) => loop S sub G k ⟨r.outs ++ st.known, .snoc st.plan r bs⟩

/-- Search with bodies nested at most `n` deep. -/
def searchN (S : Spec V) : Nat → List V → Found V
  | 0, G => ⟨G, .nil⟩
  | n + 1, G => loop S (searchN S n) G S.atoms.length ⟨G, .nil⟩

/-- Everything that can be computed from `G`, with a plan. The bound is no limit:
each level of nesting gives an attribute that was not given before. -/
def search (S : Spec V) (G : List V) : Found V := searchN S (S.atoms.length + 1) G

/-- A plan that computes `goals` from `G`, if there is one. -/
def solve (S : Spec V) (G goals : List V) : Option (Plan V) :=
  if goals ⊆ (search S G).known then some (search S G).plan else none

end SSP
