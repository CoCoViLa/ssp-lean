import SSP.Import

/-!
# Running plans of random specifications

CoCoViLa's `RandomPlansTest` can also run the generated programs. It then adds what they
compute to each problem: `"values": {"c.a0": 1, ...}`, or `null` if the program fails.
`ssp-run` runs the plans with `eval` and the same methods, and compares

* the values of the goals with those of the generated program;
* and with the values that the same steps give if a body never uses an outer value that
  was computed from another value of its inputs. The two differ only if the checker
  rejects the plan.
-/

open Lean (Json)
open SSP SSP.Import

/-! The methods, as in `RandomPlansTest`. -/

def prime : Nat := 2 ^ 31 - 1

def factor (key : List Nat) : Nat :=
  key.foldl (fun h x => (h * 1000003 + x * 48271 + 11) % prime) 7 % 2 ^ 20 + 1

/-- 3 for `c.a3`, and 4 for the method `c: f4`. -/
def number (s : String) : Option Nat := (String.ofList (s.toList.reverse.takeWhile Char.isDigit).reverse).toNat?

def methods (P : Problem) : Interp Nat Nat := fun r fs as => do
  if r.method.contains '=' then
    return r.outs.map fun _ => 1
  let i ← number r.method
  let num (v : Nat) : Option Nat := P.attributes[v]? >>= number
  let add (h : Nat) (key : List Nat) (vs : List Nat) (as : List Nat) : Option Nat :=
    (vs.zip as).foldlM (init := h) fun h (v, a) => return h + a * factor (key ++ [← num v])
  let mut h ← add (i + 1) [1] r.ins as
  for ((s, f), j) in (r.subs.zip fs).zipIdx do
    for k in [0, 1] do
      let xs ← s.ins.mapM fun x => return factor [2, i, j, k, ← num x]
      h ← add h [3, j, k] s.outs (← f xs)
  r.outs.mapM fun v => return (h % prime * factor [4, ← num v] + (← num v)) % prime

/-- The first step of a plan that computes `v`, after the steps before it. -/
def producer (v : Nat) : Plan Nat → Option (Plan Nat × Rel Nat × Bodies Nat)
  | .nil => none
  | .snoc p r bs => producer v p <|> if v ∈ r.outs then some (p, r, bs) else none

mutual
/-- The value of `v` when `fixed` is given. Nothing else is taken from outside: what a body
captures is computed again. `levels` has the captures and the steps of the body, and those
of the bodies around it. Values are not stored, so this is only for small plans. -/
partial def recomputed (I : Interp Nat Nat) (levels : List (List Nat × Plan Nat))
    (fixed : List (Nat × Nat)) (v : Nat) : Option Nat :=
  match fixed.lookup v, levels with
  | some a, _ => some a
  | none, [] => none
  | none, (K, p) :: outer =>
    if v ∈ K then recomputed I outer fixed v else
    match producer v p with
    | none => none
    | some (p, r, bs) =>
      let levels := (K, p) :: outer
      match r.ins.mapM (recomputed I levels fixed) with
      | none => none
      | some as => match I r (recomputedBodies I levels fixed bs r.subs) as with
        | none => none
        | some res => (r.outs.zip res).lookup v

partial def recomputedBodies (I : Interp Nat Nat) (levels : List (List Nat × Plan Nat))
    (fixed : List (Nat × Nat)) : Bodies Nat → List (Subtask Nat) → List (Fn Nat)
  | .cons K b bs, s :: ss =>
    (fun as => s.outs.mapM (recomputed I ((K, b) :: levels) (s.ins.zip as ++ fixed)))
      :: recomputedBodies I levels fixed bs ss
  | _, _ => []
end

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: ssp-run FILE..."
    return 2
  let results ← args.mapM fun (file : String) => IO.asTask do
    let text ← IO.FS.readFile file
    let ps ← IO.ofExcept (read text)
    let js ← IO.ofExcept (Json.parse text >>= (·.getObjVal? "problems") >>= (·.getArr?))
    let mut lines : Array (String × String) := #[]
    for (P, j) in ps.zip js do
      unless P.planned && !P.goals.isEmpty do continue
      let I := methods P
      let some σ := eval I P.plan (Store.init P.given fun _ => 0)
        | throw <| IO.userError s!"{P.name}: the plan does not run"
      let accepted := if Fast.accepts P.spec P.given P.goals P.plan then "accepted" else "rejected"
      let again := P.goals.map (recomputed I [([], P.plan)] (P.given.map (·, 0)))
      let verdict := if P.goals.map σ == again then "same" else "OTHER"
      lines := lines.push (P.name, s!"{accepted}: {verdict} values when recomputed")
      match j.getObjVal? "values" with
      | .error _ => pure ()
      | .ok .null => lines := lines.push (P.name, "the program fails")
      | .ok values =>
        let program := P.goals.map fun g => (values.getObjValAs? Nat P.attributes[g]!).toOption
        let verdict := if P.goals.map σ == program then "same" else "OTHER"
        let once := if P.overwritten.isEmpty then "" else ", with an attribute computed again"
        lines := lines.push (P.name, s!"program{once}: {verdict} values")
    return lines
  let mut counts : Std.TreeMap String (Nat × String) := {}
  for r in results do
    for (name, line) in ← IO.ofExcept r.get do
      counts := counts.alter line fun
        | none => some (1, name)
        | some (n, first) => some (n + 1, first)
  for (line, n, first) in counts do
    IO.println s!"{n} {line} (first: {first})"
  return 0
