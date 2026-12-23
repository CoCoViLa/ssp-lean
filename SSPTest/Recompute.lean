import SSP

/-!
# A subtask input that already has a value outside

    x -> y {sq};  [x -> y] -> r {at10};

`sq` squares and `at10` calls its subtask with 10, so `r` is 100 whatever the
given `x` is. A body that reuses the `y` computed outside gives `x * x`
(https://github.com/CoCoViLa/CoCoViLa/issues/144).
-/

namespace SSPTest.Recompute

open SSP

inductive A | x | y | r
  deriving DecidableEq, Repr

open A

def sq : Rel A := { ins := [x], outs := [y], method := "sq" }
def at10 : Rel A := { subs := [⟨[x], [y]⟩], ins := [], outs := [r], method := "at10" }
def S : Spec A := [sq, at10]

def I : Interp A Nat := fun rel fs as =>
  match rel.method, fs, as with
  | "sq", [], [a] => some [a * a]
  | "at10", [f], [] => f [10]
  | _, _, _ => none

/-- Reuses the outer `y`. -/
def stale : Plan A := .snoc (.snoc .nil sq .nil) at10 (.cons [y] .nil .nil)

/-- Computes `y` again in the body. -/
def recompute : Plan A := .snoc (.snoc .nil sq .nil) at10 (.cons [] (.snoc .nil sq .nil) .nil)

def result (p : Plan A) (given : Nat) : Option Nat :=
  (eval I p (Store.init [x] fun _ => given)).bind (· r)

#guard result stale 3 = some 9
#guard result recompute 3 = some 100

example : accepts S [x] [r] stale = false := by decide
example : accepts S [x] [r] recompute = true := by decide

#guard ((solve S [x] [r]).bind (result · 3)) = some 100

/-- The valuations of this specification. Only `x` is ever given. -/
def M : Family A Nat := fun G τ => G ⊆ [x] ∧ τ y = τ x * τ x ∧ τ r = 100

theorem isModel : IsModel I S M := by
  intro G τ ⟨hG, hy, hr⟩ rel hrel fs hfs
  rcases List.mem_cons.1 hrel with rfl | hrel
  · match fs, hfs with
    | [], _ => simp [I, sq, hy]
  · cases List.mem_singleton.1 hrel
    match fs, hfs with
    | [f], hfs =>
      have h := hfs.1 (fun | x => 10 | y => 100 | r => 100)
        ⟨fun a ha => by
          rcases List.mem_append.1 ha with ha | ha
          · exact ha
          · exact hG ha, rfl, rfl⟩
        (fun g hg hn => absurd (hG hg) hn)
      simpa [I, at10, hr] using h

/-- The general theorem, used on this case: every accepted plan gives 100. -/
theorem always_100 (p : Plan A) (h : accepts S [x] [r] p = true) (given : Nat) :
    result p given = some 100 := by
  obtain ⟨σ, hσ, hg⟩ := accepts_correct isModel h
    (τ := fun | x => given | y => given * given | r => 100)
    ⟨List.Subset.refl _, rfl, rfl⟩
  have hinit : (Store.init [x] fun _ => given) =
      Store.init [x] (fun | x => given | y => given * given | r => 100) := by
    funext v; cases v <;> simp [Store.init]
  unfold result
  rw [hinit, hσ]
  exact hg r List.mem_cons_self

/-!
The dependence can also go through the body of an earlier subtask: `r` has no
inputs, but its body captured `x`.

    u, x -> v {p};  [u -> v] -> r {m};  r -> y {n};  [x -> y] -> q {m};
-/

inductive B | x | u | v | r | y | q
  deriving DecidableEq, Repr

def p : Rel B := { ins := [.u, .x], outs := [.v], method := "p" }
def m₁ : Rel B := { subs := [⟨[.u], [.v]⟩], ins := [], outs := [.r], method := "m" }
def n : Rel B := { ins := [.r], outs := [.y], method := "n" }
def m₂ : Rel B := { subs := [⟨[.x], [.y]⟩], ins := [], outs := [.q], method := "m" }

def upToY : Plan B := .snoc (.snoc .nil m₁ (.cons [.x] (.snoc .nil p .nil) .nil)) n .nil

example : accepts [p, m₁, n, m₂] [.x] [.y] upToY = true := by decide
example : accepts [p, m₁, n, m₂] [.x] [.q] (.snoc upToY m₂ (.cons [.y] .nil .nil)) = false := by
  decide
example : accepts [p, m₁, n, m₂] [.x] [.q] (.snoc upToY m₂ (.cons [] upToY .nil)) = true := by
  decide

end SSPTest.Recompute
