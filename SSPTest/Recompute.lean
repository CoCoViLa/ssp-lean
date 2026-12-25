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

def result (p : Plan A) (x₀ : Nat) : Option Nat :=
  (eval I p (Store.init [x] fun _ => x₀)).bind (· r)

#guard result stale 3 = some 9
#guard result recompute 3 = some 100

example : accepts S [x] [r] stale = false := by decide
example : accepts S [x] [r] recompute = true := by decide

#guard ((solve S [x] [r]).bind (result · 3)) = some 100

/-- The valuations of this specification. Only `x` is ever given. -/
def M : Family A Nat := fun G τ => G ⊆ [x] ∧ τ y = τ x * τ x ∧ τ r = 100

theorem isModel : IsModel I S M := by
  intro G τ ⟨hG, hy, hr⟩ rel hrel fs hfs
  apply gives_map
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
theorem always_100 (p : Plan A) (h : accepts S [x] [r] p = true) (x₀ : Nat) :
    result p x₀ = some 100 := by
  obtain ⟨σ, hσ, hg⟩ := accepts_correct isModel h
    (τ := fun | x => x₀ | y => x₀ * x₀ | r => 100)
    ⟨List.Subset.refl _, rfl, rfl⟩
  have hinit : (Store.init [x] fun _ => x₀) =
      Store.init [x] (fun | x => x₀ | y => x₀ * x₀ | r => 100) := by
    funext v; cases v <;> simp [Store.init]
  unfold result
  rw [hinit, hσ]
  exact hg r List.mem_cons_self

/-!
The value 3 is given here. It can also come from a relation, as when a scheme sets it.
In the body `x` is given, so its value there may differ from the one that the relation
computes, and `r` is 100 again.
-/

def three : Rel A := { ins := [], outs := [x], method := "3" }

def I₃ : Interp A Nat := fun rel fs as => if rel.method = "3" then some [3] else I rel fs as

def M₃ : Family A Nat := fun G τ => M G τ ∧ (x ∉ G → τ x = 3)

theorem isModel₃ : IsModel I₃ (three :: S) M₃ := by
  intro G τ ⟨⟨hG, hy, hr⟩, hx⟩ rel hrel fs hfs
  rcases List.mem_cons.1 hrel with rfl | hrel
  · exact ⟨[3], by simp [I₃, three], fun v hv hvG => by
      cases List.mem_singleton.1 hv; simp [three, hx hvG]⟩
  · apply gives_map
    rcases List.mem_cons.1 hrel with rfl | hrel
    · match fs, hfs with
      | [], _ => simp [I₃, I, sq, hy]
    · cases List.mem_singleton.1 hrel
      match fs, hfs with
      | [f], hfs =>
        have h := hfs.1 (fun | x => 10 | y => 100 | r => 100)
          ⟨⟨fun a ha => by
            rcases List.mem_append.1 ha with ha | ha
            · exact ha
            · exact hG ha, rfl, rfl⟩, fun h => absurd (by simp) h⟩
          (fun g hg hn => absurd (hG hg) hn)
        simpa [I₃, I, at10, hr] using h

theorem always_100₃ (p : Plan A) (h : accepts (three :: S) [] [r] p = true) :
    (eval I₃ p fun _ => none).bind (· r) = some 100 := by
  obtain ⟨σ, hσ, hg⟩ := accepts_correct isModel₃ h
    (τ := fun | x => 3 | y => 9 | r => 100) ⟨⟨by simp, rfl, rfl⟩, fun _ => rfl⟩
  have hinit : Store.init [] (fun | x => 3 | y => 9 | r => 100) =
      (fun _ => none : Store A Nat) := by
    funext v; simp [Store.init]
  rw [hinit] at hσ
  rw [hσ]
  exact hg r List.mem_cons_self

example : accepts (three :: S) [] [r] (.snoc (.snoc (.snoc .nil three .nil) sq .nil) at10
    (.cons [y] .nil .nil)) = false := by decide
example : accepts (three :: S) [] [r] (.snoc (.snoc .nil three .nil) at10
    (.cons [] (.snoc .nil sq .nil) .nil)) = true := by decide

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

/-!
## A given attribute that a relation also computes

    a -> w {inc};  w -> b {double};  [a -> b] -> r {at10};

If `w` is given, the body has to use that value. With 1 for `w`, `r` is 2. A body that
computes `w` from `a` gives 22.
-/

inductive W | a | w | b | r | c | q
  deriving DecidableEq, Repr

def inc : Rel W := { ins := [.a], outs := [.w], method := "inc" }
def double : Rel W := { ins := [.w], outs := [.b], method := "double" }
def call : Rel W := { subs := [⟨[.a], [.b]⟩], ins := [], outs := [.r], method := "at10" }

def J : Interp W Nat := fun rel fs as =>
  match rel.method, fs, as with
  | "inc", [], [n] => some [n + 1]
  | "double", [], [n] => some [2 * n]
  | "at10", [f], [] => f [10]
  | _, _, _ => none

def useGiven : Plan W := .snoc .nil call (.cons [.w] (.snoc .nil double .nil) .nil)
def computeGiven : Plan W := .snoc .nil call (.cons [] (.snoc (.snoc .nil inc .nil) double .nil) .nil)

def W.result (p : Plan W) (g : List W) (v : W) : Option Nat :=
  (eval J p (Store.init g fun _ => 1)).bind (· v)

#guard W.result useGiven [.w] .r = some 2
#guard W.result computeGiven [.w] .r = some 22

example : accepts [inc, double, call] [.w] [.r] useGiven = true := by decide
example : accepts [inc, double, call] [.w] [.r] computeGiven = false := by decide
-- Without a given `w`, there is no other way.
example : accepts [inc, double, call] [] [.r] computeGiven = true := by decide

/-!
So a value depends on what the bodies computed for it. Here `r` is computed first, and
its body computes `w`. Then `w` is an input of another subtask:

    r -> c {double};  [w -> c] -> q {at10};
-/

def last : Rel W := { ins := [.r], outs := [.c], method := "double" }
def again : Rel W := { subs := [⟨[.w], [.c]⟩], ins := [], outs := [.q], method := "at10" }

def T : Spec W := [inc, double, call, last, again]

def reuse : Plan W := .snoc computeGiven again (.cons [.r] (.snoc .nil last .nil) .nil)
def redo : Plan W := .snoc .nil again (.cons [] (.snoc useGiven last .nil) .nil)

#guard W.result reuse [] .q = some 44
#guard W.result redo [] .q = some 40

example : accepts T [] [.q] reuse = false := by decide
example : accepts T [] [.q] redo = true := by decide

end SSPTest.Recompute
