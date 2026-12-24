import Std.Data.HashMap
import SSP.Contexts

/-!
# A fast plan checker

`SSP.check` is written for proofs: its contexts are functions, and its lists of
dependencies can grow exponentially with the length of a plan. Here attributes
are numbers, a context is a hash map, and the attributes a value depends on are
the bits of one number.

`Fast.accepts_eq` shows that both checkers give the same answer, so everything
proved about `SSP.accepts` holds for `Fast.accepts`.
-/

namespace SSP.Fast

/-- The known attributes. Bit `i` of the entry of `v` is set if `v` depends on `i`. -/
abbrev Ctx := Std.HashMap Nat Nat

/-- The set of the attributes `vs`. -/
def mask : List Nat → Nat
  | [] => 0
  | v :: vs => 1 <<< v ||| mask vs

/-- What the attributes `vs` depend on. -/
def deps (F : Ctx) : List Nat → Nat
  | [] => 0
  | v :: vs => F[v]?.getD 0 ||| deps F vs

/-- The context in which exactly the attributes `G` are given. -/
def init : List Nat → Ctx
  | [] => ∅
  | v :: G => (init G).insert v (1 <<< v)

/-- Add the attributes `outs`, which depend on `T`. -/
def extend (F : Ctx) (T : Nat) : List Nat → Ctx
  | [] => F
  | v :: outs => (extend F T outs).insertIfNew v (1 <<< v ||| T)

def capture (F : Ctx) : List Nat → Ctx
  | [] => ∅
  | v :: K =>
    match F[v]? with
    | some D => (capture F K).insert v D
    | none => capture F K

/-- The context of a body with subtask inputs `X` and captures `K`. -/
def enter (F : Ctx) (K : List Nat) : List Nat → Ctx
  | [] => capture F K
  | v :: X => (enter F K X).insert v (1 <<< v)

/-- `v` is known and does not depend on the attributes in `X`. -/
def clean (F : Ctx) (X : Nat) (v : Nat) : Bool :=
  match F[v]? with
  | some D => D &&& X == 0
  | none => false

/-- `K` may be captured for a subtask with the inputs `ins`, which are the set `X`. -/
def capturesOk (F : Ctx) (ins K : List Nat) (X : Nat) : Bool :=
  K.all fun v => v ∈ ins || clean F X v

mutual
def check (S : Spec Nat) : Plan Nat → Ctx → Option Ctx
  | .nil, F => some F
  | .snoc p r bs, F =>
    match check S p F with
    | none => none
    | some F' =>
      if r ∈ S ∧ r.ins.all F'.contains ∧ checkBodies S bs r.subs F' then
        some (extend F' (deps F' (r.ins ++ captured bs r.subs)) r.outs)
      else none

def checkBodies (S : Spec Nat) : Bodies Nat → List (Subtask Nat) → Ctx → Bool
  | .nil, [], _ => true
  | .cons K p bs, s :: ss, F =>
    capturesOk F s.ins K (mask s.ins) &&
    (match check S p (enter F K s.ins) with
      | none => false
      | some D => s.outs.all D.contains) &&
    checkBodies S bs ss F
  | _, _, _ => false
end

/-- `p` computes the attributes `goals` from the given attributes `G`. -/
def accepts (S : Spec Nat) (G goals : List Nat) (p : Plan Nat) : Bool :=
  match check S p (init G) with
  | none => false
  | some F => goals.all F.contains

/-! ## Both checkers agree -/

/-- The number `m` and the list `D` are the same set. -/
def SameSet (m : Nat) (D : List Nat) : Prop := ∀ i, m.testBit i = true ↔ i ∈ D

/-- The entries for one attribute agree. -/
def SameEntry : Option Nat → Option (List Nat) → Prop
  | some m, some D => SameSet m D
  | none, none => True
  | _, _ => False

/-- Both contexts know the same attributes with the same dependencies. -/
def Same (F : Ctx) (C : SSP.Ctx Nat) : Prop := ∀ v, SameEntry F[v]? (C v)

theorem sameSet_single (v : Nat) : SameSet (1 <<< v) [v] := by
  intro i
  simp [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]

theorem SameSet.append {m n : Nat} {D E : List Nat} (h₁ : SameSet m D) (h₂ : SameSet n E) :
    SameSet (m ||| n) (D ++ E) := by
  intro i
  rw [Nat.testBit_or, Bool.or_eq_true, List.mem_append, h₁ i, h₂ i]

theorem sameSet_mask : ∀ vs : List Nat, SameSet (mask vs) vs
  | [] => fun i => by simp [mask]
  | v :: vs => (sameSet_single v).append (sameSet_mask vs)

theorem Same.contains {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) (v : Nat) :
    F.contains v = C.knows v := by
  have := h v
  unfold SSP.Ctx.knows
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases hF : F[v]? <;> cases hC : C v <;> simp_all [SameEntry]

theorem Same.all {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) (vs : List Nat) :
    vs.all F.contains = vs.all C.knows := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.all_cons, List.all_cons, h.contains, ih]

theorem Same.deps {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) :
    ∀ vs : List Nat, SameSet (deps F vs) (C.deps vs)
  | [] => fun i => by simp [Fast.deps, SSP.Ctx.deps]
  | v :: vs => by
    unfold Fast.deps SSP.Ctx.deps
    rw [List.flatMap_cons]
    refine SameSet.append ?_ (h.deps vs)
    have := h v
    cases hF : F[v]? <;> cases hC : C v <;> simp_all [SameEntry]
    exact fun i => by simp

theorem same_init : ∀ G : List Nat, Same (init G) (SSP.Ctx.init G)
  | [] => fun v => by simp [init, SSP.Ctx.init, SameEntry]
  | g :: G => fun v => by
    have ih := same_init G v
    unfold init
    rw [Std.HashMap.getElem?_insert]
    by_cases hv : g = v
    · subst hv
      simpa [SSP.Ctx.init, SameEntry] using sameSet_single g
    · have : v ≠ g := fun h => hv h.symm
      simpa [SSP.Ctx.init, hv, this] using ih

/-- `extend` keeps the entries of `F` and adds one for each new output, as
`SSP.Ctx.extend` does. -/
theorem getElem?_extend (F : Ctx) (T : Nat) : ∀ (outs : List Nat) (v : Nat),
    (extend F T outs)[v]? =
      match F[v]? with
      | some m => some m
      | none => if v ∈ outs then some (1 <<< v ||| T) else none
  | [], v => by cases hF : F[v]? <;> simp [extend, hF]
  | o :: outs, v => by
    have ih := getElem?_extend F T outs
    rw [extend, Std.HashMap.getElem?_insertIfNew, ih v]
    by_cases hv : o = v
    · subst hv
      cases hF : F[o]? <;> by_cases ho : o ∈ outs <;>
        simp [Std.HashMap.mem_iff_isSome_getElem?, ih o, hF, ho]
    · have : v ≠ o := fun h => hv h.symm
      cases hF : F[v]? <;> simp [hv, this]

theorem Same.extend {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) {T : Nat} {D : List Nat}
    (hT : SameSet T D) : ∀ outs : List Nat, Same (extend F T outs) (C.extend outs D) :=
  fun outs v => by
    have := h v
    rw [getElem?_extend]
    unfold SSP.Ctx.extend
    cases hF : F[v]? <;> cases hC : C v <;> simp_all [SameEntry]
    by_cases ho : v ∈ outs
    · simpa [ho, SameEntry] using (sameSet_single v).append hT
    · simp [ho]

/-- `capture` keeps the entries of the attributes `K`. -/
theorem getElem?_capture (F : Ctx) : ∀ (K : List Nat) (v : Nat),
    (capture F K)[v]? = if v ∈ K then F[v]? else none
  | [], v => by simp [capture]
  | k :: K, v => by
    have ih := getElem?_capture F K v
    unfold capture
    by_cases hv : k = v
    · subst hv
      cases hF : F[k]? <;> simp [hF, ih]
    · have : v ≠ k := fun h => hv h.symm
      cases hF : F[k]? <;> simp [Std.HashMap.getElem?_insert, hv, this, ih]

theorem Same.capture {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) :
    ∀ K : List Nat, Same (capture F K) fun v => if v ∈ K then C v else none :=
  fun K v => by
    by_cases hv : v ∈ K
    · simpa [getElem?_capture, hv] using h v
    · simp [getElem?_capture, hv, SameEntry]

theorem Same.enter {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) (K : List Nat) :
    ∀ X : List Nat, Same (enter F K X) (C.enter X K)
  | [] => fun v => by simpa [Fast.enter, SSP.Ctx.enter] using h.capture K v
  | x :: X => fun v => by
    have ih := h.enter K X v
    unfold Fast.enter
    rw [Std.HashMap.getElem?_insert]
    unfold SSP.Ctx.enter at ih ⊢
    by_cases hv : x = v
    · subst hv
      simpa [SameEntry] using sameSet_single x
    · have : v ≠ x := fun h => hv h.symm
      simpa [hv, this] using ih

theorem Same.clean {F : Ctx} {C : SSP.Ctx Nat} (h : Same F C) (X : List Nat) (v : Nat) :
    clean F (mask X) v = C.clean X v := by
  have := h v
  unfold Fast.clean SSP.Ctx.clean
  cases hF : F[v]? with
  | none => cases hC : C v <;> simp_all [SameEntry]
  | some m =>
    cases hC : C v with
    | none => simp_all [SameEntry]
    | some D =>
      rw [hF, hC] at this
      have key : m &&& mask X = 0 ↔ ∀ d ∈ D, d ∉ X := by
        constructor
        · intro h0 d hd hX
          have h1 : (m &&& mask X).testBit d = true := by
            rw [Nat.testBit_and, (this d).2 hd, (sameSet_mask X d).2 hX]; rfl
          rw [h0] at h1
          simp at h1
        · intro hD
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and, Nat.zero_testBit]
          cases hm : m.testBit i with
          | false => rfl
          | true =>
            cases hx : (mask X).testBit i with
            | false => rfl
            | true => exact absurd ((sameSet_mask X i).1 hx) (hD i ((this i).1 hm))
      rw [Bool.eq_iff_iff]
      simpa using key

/-- Both checks fail, or both succeed with the same context. -/
def SameResult : Option Ctx → Option (SSP.Ctx Nat) → Prop
  | some F, some C => Same F C
  | none, none => True
  | _, _ => False

mutual
theorem check_same {S : Spec Nat} : ∀ (p : Plan Nat) {F : Ctx} {C : SSP.Ctx Nat}, Same F C →
    SameResult (check S p F) (SSP.check S p C)
  | .nil, F, C, h => by rw [check, SSP.check]; exact h
  | .snoc p r bs, F, C, h => by
    have ih := check_same (S := S) p h
    rw [check, SSP.check]
    cases hF : check S p F with
    | none => cases hC : SSP.check S p C <;> simp_all [SameResult]
    | some F' =>
      cases hC : SSP.check S p C with
      | none => simp_all [SameResult]
      | some C' =>
        rw [hF, hC] at ih
        have ih : Same F' C' := ih
        simp only [ih.all, checkBodies_same (S := S) bs ih]
        split
        · exact ih.extend (ih.deps _) _
        · trivial

theorem checkBodies_same {S : Spec Nat} : ∀ (bs : Bodies Nat) {ss : List (Subtask Nat)}
    {F : Ctx} {C : SSP.Ctx Nat}, Same F C → checkBodies S bs ss F = SSP.checkBodies S bs ss C
  | .nil, [], _, _, _ => by rw [checkBodies, SSP.checkBodies]
  | .nil, _ :: _, _, _, _ => by simp [checkBodies, SSP.checkBodies]
  | .cons _ _ _, [], _, _, _ => by simp [checkBodies, SSP.checkBodies]
  | .cons K p bs, s :: ss, F, C, h => by
    have ih := check_same (S := S) p (h.enter K s.ins)
    rw [checkBodies, SSP.checkBodies, checkBodies_same (S := S) bs h]
    simp only [capturesOk, h.clean]
    congr 2
    cases hF : check S p (enter F K s.ins) with
    | none => cases hC : SSP.check S p (C.enter s.ins K) <;> simp_all [SameResult]
    | some F' =>
      cases hC : SSP.check S p (C.enter s.ins K) with
      | none => simp_all [SameResult]
      | some C' =>
        rw [hF, hC] at ih
        exact Same.all ih _
end

/-- **The fast checker gives the same answer as the checker of the proofs.** -/
theorem accepts_eq (S : Spec Nat) (G goals : List Nat) (p : Plan Nat) :
    accepts S G goals p = SSP.accepts S G goals p := by
  have h := check_same (S := S) p (same_init G)
  unfold accepts SSP.accepts
  cases hF : check S p (init G) with
  | none => cases hC : SSP.check S p (SSP.Ctx.init G) <;> simp_all [SameResult]
  | some F =>
    cases hC : SSP.check S p (SSP.Ctx.init G) with
    | none => simp_all [SameResult]
    | some C =>
      rw [hF, hC] at h
      exact Same.all h _

/-- Programs that the checker accepts. -/
abbrev Checked (L : System Nat) := { P : Program Nat // P.ok L = true }

/-- Add the subtask `c` with the plan `p`, if the fast checker accepts it. -/
def Checked.add {L : System Nat} (P : Checked L) (c : IndepSubtask Nat) (p : Plan Nat) :
    Checked L :=
  if h : accepts (L.usable P.1.solved c.ctx) c.ins c.outs p = true then
    ⟨(c, p) :: P.1, by rw [accepts_eq] at h; simp [Program.ok, h, P.2]⟩
  else P

end SSP.Fast
