import SSP

/-!
# Independent subtasks

    class C { x -> y {f};  [C |- x -> y] -> z {at5}; }
    class Main { x -> y {f};  [C |- x -> y], x, y -> r {add}; }

`C` uses itself as a context. Both classes have `x`, `y` and a method `f`, but these
have nothing to do with each other: `f` doubles in `C` and squares in `Main`.
-/

namespace SSPTest.Contexts

open SSP

inductive A | x | y | z | r
  deriving DecidableEq, Repr

open A

def sub : IndepSubtask A := { ctx := "C", ins := [x], outs := [y] }

def f : Rel A := { ins := [x], outs := [y], method := "f" }
def at5 : Rel A := { indep := [sub], ins := [], outs := [z], method := "at5" }
def add : Rel A := { indep := [sub], ins := [x, y], outs := [r], method := "add" }

def L : System A := [("C", [f, at5]), ("Main", [f, add])]

/-- `r` from `x` in the main class. -/
def goal : IndepSubtask A := { ctx := "Main", ins := [x], outs := [r] }

def I : Methods A Nat := fun C rel hs _ as =>
  match C, rel.method, hs, as with
  | "C", "f", [], [a] => some [2 * a]
  | "C", "at5", [h], [] => h [5]
  | "Main", "f", [], [a] => some [a * a]
  | "Main", "add", [h], [a, b] => (h [a]).map (·.map (· + b))
  | _, _, _, _ => none

def solveSub : Plan A := .snoc .nil f .nil
def main : Plan A := .snoc (.snoc .nil f .nil) add .nil

def P : Program A := [(goal, main), (sub, solveSub)]

example : P.ok L = true := by decide

-- 2 * 3 from the subtask, and 3 * 3 from outside.
#guard P.fn I goal [3] = some [15]

-- The program that the search finds gives the same.
#guard ((L.solve goal).bind (·.fn I goal [3])) = some [15]

-- Also when the problem is a subtask of another one, it is planned once.
#guard (L.solve sub).map (·.solved) = some [sub]

/-- The subtask has to be solved before it is used. -/
example : Program.ok L [(sub, solveSub), (goal, main)] = false := by decide
example : Program.ok L [(goal, main)] = false := by decide

/-- A plan in `C` cannot use the relations of `Main`. -/
example : Program.ok L [({ sub with outs := [r] }, main), (sub, solveSub)] = false := by decide

/-- `C` can use itself: `z` needs `y` from `x`, but not `z`. -/
example : L.Solvable { ctx := "C", ins := [], outs := [z] } := by
  intro v hv; cases List.mem_singleton.1 hv; decide

/-- A subtask that is only solvable with itself is not solvable. -/
def circular : System A :=
  [("C", [{ indep := [sub], ins := [], outs := [y], method := "f" }])]

example : ¬ DerivesIn circular "C" [x] y := by decide

/-- Nothing computed outside can be used: a dependent subtask could take `z` from
outside, the independent one cannot. -/
def outside (independent : Bool) : System A :=
  let s : Subtask A := ⟨[x], [y]⟩
  [("C", [{ ins := [x, z], outs := [y], method := "f" },
    if independent then { indep := [{ s with ctx := "C" }], ins := [], outs := [r], method := "m" }
    else { subs := [s], ins := [], outs := [r], method := "m" }])]

example : DerivesIn (outside false) "C" [z] r := by decide
example : ¬ DerivesIn (outside true) "C" [z] r := by decide

/-! The valuations of both classes, and what `ok_correct` says about `P`. -/

def M : String → Family A Nat
  | "C" => fun G τ => G ⊆ [x] ∧ τ y = 2 * τ x ∧ τ z = 10
  | "Main" => fun _ τ => τ y = τ x * τ x ∧ τ r = 2 * τ x + τ y
  | _ => fun _ _ => False

theorem isModel : IsModelIn I L M := by
  intro C G τ hτ rel hrel hs hhs fs hfs
  apply gives_map
  by_cases hC : C = "C"
  · subst hC
    obtain ⟨_, hy, hz⟩ := hτ
    rcases List.mem_cons.1 hrel with rfl | hrel
    · match hs, hhs with
      | [], _ => simp [I, f, hy]
    · cases List.mem_singleton.1 hrel
      match hs, hhs with
      | [h₀], hhs =>
        have h := hhs.1 (fun | x => 5 | y => 10 | z => 10 | r => 0) ⟨List.Subset.refl _, rfl, rfl⟩
        simpa [I, at5, sub, hz] using h
  · by_cases hC' : C = "Main"
    · subst hC'
      obtain ⟨hy, hr⟩ := hτ
      rcases List.mem_cons.1 hrel with rfl | hrel
      · match hs, hhs with
        | [], _ => simp [I, f, hy]
      · cases List.mem_singleton.1 hrel
        match hs, hhs with
        | [h₀], hhs =>
          have h := hhs.1 (fun | x => τ x | y => 2 * τ x | z => 10 | r => 0)
            ⟨List.Subset.refl _, rfl, rfl⟩
          simp [sub] at h
          simp [I, add, h, hr]
    · unfold M at hτ; split at hτ <;> simp_all

/-- Every accepted program for `goal` computes `2 * x + x * x`. -/
theorem always (Q : Program A) (hQ : Q.ok L = true) (hg : goal ∈ Q.solved) (a : Nat) :
    Q.fn I goal [a] = some [2 * a + a * a] :=
  ok_correct isModel hQ goal hg
    (fun | x => a | y => a * a | z => 0 | r => 2 * a + a * a) ⟨rfl, rfl⟩

end SSPTest.Contexts
