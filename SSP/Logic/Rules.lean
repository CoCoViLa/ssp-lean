import SSP.Logic.Natural
import SSP.Meta.Countermodel

/-!
# The rules derive what intuitionistic logic derives

Read as formulas, the relations of a specification entail that the goals follow
from the given attributes exactly if the goals are derivable by the structural
synthesis rules (`Derives`). So the restricted rules lose nothing. This is
Theorem 2 of [MintsTyugu1982Justification, p. 228], Theorem 1 of
[MintsTyugu1982Completeness, p. 293] and Theorem 3.2 of [MatskinTyugu2001, p. 8],
without the program terms.

The papers transform a normal form of the natural deduction. Here the proof goes
through Kripke models: a goal that the rules do not derive has a countermodel
(`exists_refutes`), and natural deduction is sound for it.

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
* [MintsTyugu1982Completeness]: `papers/pdf/mints-tyugu-1982-completeness-ru.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSP

variable {V : Type}

/-- `[x -> y]` as the formula `x → y`. -/
def Subtask.formula (s : Subtask V) : Formula V := .imp (.vars s.ins) (.vars s.outs)

/-- `[x -> y], a -> b` as the formula `(x → y) → a → b`. -/
def Rel.formula (r : Rel V) : Formula V :=
  .imp (.all (r.subs.map Subtask.formula)) (.imp (.vars r.ins) (.vars r.outs))

/-- The rules are admissible in natural deduction. -/
theorem Derives.entails {S : Spec V} {Γ : List V} {v : V} (h : Derives S Γ v) :
    ∀ Δ : List (Formula V), (∀ r ∈ S, Entails Δ r.formula) → (∀ g ∈ Γ, Entails Δ (.var g)) →
    Entails Δ (.var v) := by
  induction h with
  | given hv => exact fun Δ _ hΓ => hΓ _ hv
  | @rel Γ r b hr _ _ hb ihi ihs =>
    intro Δ hS hΓ
    have hsubs : Entails Δ (.all (r.subs.map Subtask.formula)) := by
      refine entails_all.2 fun A hA => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA
      have hw : Δ ⊆ Formula.vars s.ins :: Δ := fun _ h => List.mem_cons_of_mem _ h
      refine .impI (entails_vars.2 fun y hy => ihs s hs y hy _ (fun r hr => (hS r hr).weaken hw)
        fun g hg => ?_)
      rcases List.mem_append.1 hg with hg | hg
      · exact entails_vars.1 (.hyp List.mem_cons_self) g hg
      · exact (hΓ g hg).weaken hw
    exact entails_vars.1 (.impE (.impE (hS r hr) hsubs)
      (entails_vars.2 fun a ha => ihi a ha Δ hS hΓ)) b hb

/-- The Kripke model given by a list of worlds, ordered by inclusion. -/
def Kripke.ofWorlds (Ws : List (List V)) : Kripke V where
  World := { w // w ∈ Ws }
  le u w := u.1 ⊆ w.1
  refl _ := List.Subset.refl _
  trans h₁ h₂ := List.Subset.trans h₁ h₂
  val w v := v ∈ w.1
  mono h _ hv := h hv

/-- The relations of `S` hold in worlds that are closed under them. -/
theorem forces_rel {S : Spec V} {Ws : List (List V)} (hW : ∀ w ∈ Ws, Closed S Ws w) {r : Rel V}
    (hr : r ∈ S) (w : (Kripke.ofWorlds Ws).World) : (Kripke.ofWorlds Ws).Forces w r.formula := by
  intro w₁ _ hsubs w₂ h₁₂ hins
  refine forces_vars.2 fun b hb => hW w₂.1 w₂.2 r hr (fun a ha => forces_vars.1 hins a ha) ?_ hb
  intro s hs w' hw' hle hin y hy
  have hsub := forces_all.1 hsubs s.formula (List.mem_map.2 ⟨s, hs, rfl⟩)
  exact forces_vars.1 (hsub ⟨w', hw'⟩ (List.Subset.trans h₁₂ hle)
    (forces_vars.2 fun x hx => hin hx)) y hy

/-- **The structural synthesis rules are complete for intuitionistic logic.** -/
theorem derives_iff_entails [DecidableEq V] {S : Spec V} {G goals : List V} :
    (∀ g ∈ goals, Derives S G g) ↔
      Entails (S.map Rel.formula) (.imp (.vars G) (.vars goals)) := by
  constructor
  · intro h
    refine .impI (entails_vars.2 fun g hg => (h g hg).entails _ (fun r hr => ?_) fun x hx => ?_)
    · exact .hyp (List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    · exact entails_vars.1 (.hyp List.mem_cons_self) x hx
  · intro h g hg
    apply Classical.byContradiction
    intro hn
    obtain ⟨Ws, hW, w, hw, hG, hgw⟩ := exists_refutes hn
    have hS : ∀ A ∈ S.map Rel.formula, (Kripke.ofWorlds Ws).Forces ⟨w, hw⟩ A := by
      intro A hA
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
      exact forces_rel hW hr _
    have hgoals := h.sound (Kripke.ofWorlds Ws) ⟨w, hw⟩ hS ⟨w, hw⟩ (List.Subset.refl _)
      (forces_vars.2 fun x hx => hG hx)
    exact hgw (forces_vars.1 hgoals g hg)

/-- **There is an accepted plan exactly if intuitionistic logic says so.** -/
theorem accepted_iff_entails [DecidableEq V] {S : Spec V} {G goals : List V} :
    (∃ p, accepts S G goals p = true) ↔
      Entails (S.map Rel.formula) (.imp (.vars G) (.vars goals)) :=
  derivable_iff_accepted.symm.trans derives_iff_entails

end SSP
