import SSP.Contexts
import SSP.Logic.Modal

/-!
# Independent subtasks and S4

Mints and Tyugu say that planning with independent subtasks is complete for a
fragment of the modal logic S4 [MintsTyugu1990, §1, p. 180], [MatskinTyugu2001, §5.2,
p. 19]. The proof is in a paper of Mints from 1984 that we do not have, and it is
about the PRIZ system, so the theorem here may differ from his.

An independent subtask `[C |- x -> y]` is read as `□(x → y)`, and a relation holds
necessarily. An attribute `x` of the context `C` becomes the variable `(C, x)`, so
all contexts together give one list of formulas. Then a system without dependent
subtasks can solve exactly what follows from it in S4 (`solvable_iff_s4`).

It makes no difference if all worlds are possible in each other, as in S5
(`solvable_iff_total`): such specifications cannot tell the two logics apart.

## References

* [MintsTyugu1990]: `papers/pdf/mints-tyugu-1990-propositional-logic-programming.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSP

open Modal

variable {V : Type}

/-- The attributes `vs` of the context `C`. -/
def varsIn (C : String) (vs : List V) : Modal.Formula (String × V) := .vars (vs.map (C, ·))

/-- `[C |- x -> y]` without the box: `x → y`. -/
def IndepSubtask.formula (c : IndepSubtask V) : Modal.Formula (String × V) :=
  .imp (varsIn c.ctx c.ins) (varsIn c.ctx c.outs)

/-- `[C' |- x -> y], a -> b` in the context `C`, without the outer box:
`□(x → y) → a → b`. -/
def Rel.modal (C : String) (r : Rel V) : Modal.Formula (String × V) :=
  .imp (.all (r.indep.map fun c => .box c.formula)) (.imp (varsIn C r.ins) (varsIn C r.outs))

/-- All relations of all contexts. -/
def System.formulas (L : System V) : List (Modal.Formula (String × V)) :=
  L.flatMap fun C => (L.spec C.1).map (Rel.modal C.1)

/-- The relations have no dependent subtasks. -/
def System.OnlyIndep (L : System V) : Prop := ∀ C, ∀ r ∈ L.spec C, r.subs = []

theorem mem_formulas {L : System V} {F : Modal.Formula (String × V)} :
    F ∈ L.formulas ↔ ∃ C, ∃ r ∈ L.spec C, Rel.modal C r = F := by
  unfold System.formulas
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨C, _, r, hr, rfl⟩
    exact ⟨C.1, r, hr, rfl⟩
  · rintro ⟨C, r, hr, rfl⟩
    cases hS : L.lookup C with
    | none => simp [System.spec, hS] at hr
    | some S =>
      obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.1 hS
      exact ⟨(C, S), by simp [h], r, hr, rfl⟩

theorem s4_varsIn {Γ : List (Modal.Formula (String × V))} {C : String} {vs : List V} :
    S4 Γ (varsIn C vs) ↔ ∀ v ∈ vs, S4 Γ (.var (C, v)) := by
  rw [varsIn, s4_vars, List.forall_mem_map]

theorem holds_varsIn {K : Modal.Kripke (String × V)} {w : K.World} {C : String} {vs : List V} :
    K.Holds w (varsIn C vs) ↔ ∀ v ∈ vs, K.val w (C, v) := by
  rw [varsIn, holds_vars, List.forall_mem_map]

/-- The rules are admissible in S4. Dependent subtasks are left out of the formulas,
which only makes these stronger. -/
theorem DerivesIn.s4 {L : System V} {C : String} {Γ : List V} {v : V}
    (h : DerivesIn L C Γ v) : ∀ Δ, L.formulas.map .box ⊆ Δ → (∀ g ∈ Γ, S4 Δ (.var (C, g))) →
    S4 Δ (.var (C, v)) := by
  induction h with
  | given hv => exact fun _ _ hΓ => hΓ _ hv
  | @rel C Γ r b hr _ _ _ hb ihi _ ihc =>
    intro Δ hΔ hΓ
    have hrel : S4 Δ (Rel.modal C r) :=
      .boxE (.hyp (hΔ (List.mem_map.2 ⟨_, mem_formulas.2 ⟨C, r, hr, rfl⟩, rfl⟩)))
    refine s4_varsIn.1 (.impE (.impE hrel (s4_all.2 ?_))
      (s4_varsIn.2 fun a ha => ihi a ha Δ hΔ hΓ)) b hb
    refine List.forall_mem_map.2 fun c hc => .boxI (.impI (s4_varsIn.2 fun y hy => ?_)) hΔ
    exact ihc c hc y hy _ (fun _ h => List.mem_cons_of_mem _ h)
      (s4_varsIn.1 (.hyp List.mem_cons_self))

/-- A world for each context `C` and list `Γ` of attributes of it: what is derivable
from `Γ` in `C`, and from nothing in the other contexts. All worlds are possible. -/
def System.kripke (L : System V) : Modal.Kripke (String × V) where
  World := String × List V
  le _ _ := True
  refl _ := trivial
  trans _ _ := trivial
  val w a := DerivesIn L a.1 (if a.1 = w.1 then w.2 else []) a.2

/-- The relations hold in all worlds. -/
theorem kripke_modal {L : System V} (hL : L.OnlyIndep) {C : String} {r : Rel V}
    (hr : r ∈ L.spec C) (w : L.kripke.World) : L.kripke.Holds w (Rel.modal C r) := by
  intro hc hi
  refine holds_varsIn.2 fun b hb => .rel hr (holds_varsIn.1 hi) (by simp [hL C r hr]) ?_ hb
  intro c hcr y hy
  have h := holds_all.1 hc _ (List.mem_map.2 ⟨c, hcr, rfl⟩) (c.ctx, c.ins) trivial
  have := holds_varsIn.1 (h (holds_varsIn.2 fun x hx => .given (by simpa using hx))) y hy
  simpa [System.kripke] using this

/-- What holds in all models in which all worlds are possible, can be solved. -/
theorem solvable_of_total {L : System V} (hL : L.OnlyIndep) {c : IndepSubtask V}
    (h : ∀ K : Modal.Kripke (String × V), (∀ u w, K.le u w) → ∀ w,
      (∀ F ∈ L.formulas.map .box, K.Holds w F) → K.Holds w c.formula) : L.Solvable c := by
  intro y hy
  have := h L.kripke (fun _ _ => trivial) (c.ctx, c.ins)
    (List.forall_mem_map.2 fun F hF w _ => by
      obtain ⟨C, r, hr, rfl⟩ := mem_formulas.1 hF
      exact kripke_modal hL hr w)
  have := holds_varsIn.1 (this (holds_varsIn.2 fun x hx => .given (by simpa using hx))) y hy
  simpa [System.kripke] using this

/-- **Without dependent subtasks, a problem is solvable exactly if S4 says so.** -/
theorem solvable_iff_s4 {L : System V} (hL : L.OnlyIndep) {c : IndepSubtask V} :
    L.Solvable c ↔ S4 (L.formulas.map .box) c.formula := by
  constructor
  · refine fun h => .impI (s4_varsIn.2 fun y hy => (h y hy).s4 _ ?_ ?_)
    · exact fun _ h => List.mem_cons_of_mem _ h
    · exact s4_varsIn.1 (.hyp List.mem_cons_self)
  · exact fun h => solvable_of_total hL fun K _ => h.sound K

/-- **S5 gives the same answer**: only models in which all worlds are possible matter. -/
theorem solvable_iff_total {L : System V} (hL : L.OnlyIndep) {c : IndepSubtask V} :
    L.Solvable c ↔ ∀ K : Modal.Kripke (String × V), (∀ u w, K.le u w) → ∀ w,
      (∀ F ∈ L.formulas.map .box, K.Holds w F) → K.Holds w c.formula :=
  ⟨fun h K _ => ((solvable_iff_s4 hL).1 h).sound K, solvable_of_total hL⟩

end SSP
