import SSP.Core.Syntax

/-!
# Running a plan

Methods are arbitrary functions. A method gets one function for each subtask
of its relation, and the values of its inputs. A run fails (`none`) when it
reads an attribute that has no value or when a method fails.

The papers extract a λ-term from a derivation instead
[MintsTyugu1982Justification, §4, p. 224–226], [MatskinTyugu2001, Def. 3.4,
p. 10]. There a method with subtasks is a constant `F` that is applied to the
terms `λa.b` of its subtasks; here it is applied to the functions of
`evalBodies`.

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSP

variable {V α : Type} [DecidableEq V]

/-- The program of a subtask: values of its inputs to values of its outputs. -/
abbrev Fn (α : Type) := List α → Option (List α)

/-- The methods that realize the relations. -/
abbrev Interp (V α : Type) := Rel V → List (Fn α) → Fn α

/-- The values computed so far. -/
abbrev Store (V α : Type) := V → Option α

namespace Store

/-- The store in which the attributes `G` have the values given by `τ`. -/
def init (G : List V) (τ : V → α) : Store V α := fun v => if v ∈ G then some (τ v) else none

def read (σ : Store V α) : List V → Option (List α)
  | [] => some []
  | v :: vs =>
    match σ v, read σ vs with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- Give values to the attributes `outs` that do not have one yet. -/
def assign (σ : Store V α) (outs : List V) (as : List α) : Store V α := fun v =>
  match σ v with
  | some a => some a
  | none => (outs.zip as).lookup v

/-- The store a body starts with: the subtask's inputs `X` with the values it is
called with, and the captured attributes `K`. -/
def enter (σ : Store V α) (X K : List V) (as : List α) : Store V α := fun v =>
  if v ∈ X then (X.zip as).lookup v else if v ∈ K then σ v else none

end Store

mutual
def eval (I : Interp V α) : Plan V → Store V α → Option (Store V α)
  | .nil, σ => some σ
  | .snoc p r bs, σ =>
    match eval I p σ with
    | none => none
    | some σ' =>
      match σ'.read r.ins with
      | none => none
      | some as =>
        match I r (evalBodies I bs r.subs σ') as with
        | none => none
        | some res => some (σ'.assign r.outs res)

def evalBodies (I : Interp V α) : Bodies V → List (Subtask V) → Store V α → List (Fn α)
  | .cons K p bs, s :: ss, σ =>
    (fun as =>
      match eval I p (σ.enter s.ins K as) with
      | none => none
      | some σ' => σ'.read s.outs) :: evalBodies I bs ss σ
  | _, _, _ => []
end

end SSP
