import SSP.Core.Derivable
import SSP.Core.Checker

/-!
# The checker is sound

Everything an accepted plan computes is derivable.
-/

namespace SSP

variable {V : Type} [DecidableEq V]

namespace Ctx

theorem knows_init {G : List V} {v : V} : (init G).knows v = true ↔ v ∈ G := by
  unfold knows init; split <;> simp_all

theorem knows_extend {C : Ctx V} {outs T : List V} {v : V} :
    (C.extend outs T).knows v = true ↔ C.knows v = true ∨ v ∈ outs := by
  unfold knows extend
  cases h : C v with
  | some D => simp
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_or]; split <;> simp_all

theorem knows_enter {C : Ctx V} {X K : List V} {v : V} (h : (C.enter X K).knows v = true) :
    v ∈ X ∨ C.knows v = true := by
  unfold knows enter at *
  split at h
  · exact .inl ‹_›
  · split at h
    · exact .inr h
    · simp at h

end Ctx

/-- Unfolds one accepted step. -/
theorem check_snoc {S : Spec V} {p : Plan V} {r : Rel V} {bs : Bodies V} {G : List V}
    {C D : Ctx V} (h : check S G (.snoc p r bs) C = some D) :
    ∃ C', check S G p C = some C' ∧ r ∈ S ∧ (∀ a ∈ r.ins, C'.knows a = true) ∧
      checkBodies S G bs r.subs C' = true ∧ D = C'.extend (r.outs.filter (· ∉ G))
        (C'.deps (r.ins ++ captured bs r.subs) ++ bs.computes) := by
  rw [check] at h
  split at h
  · simp at h
  · rename_i C' hC'
    split at h
    · rename_i hc
      obtain ⟨hr, hi, hb⟩ := hc
      exact ⟨C', hC', hr, List.all_eq_true.1 hi, hb, (Option.some.inj h).symm⟩
    · simp at h

/-- Unfolds one accepted body. -/
theorem checkBodies_cons {S : Spec V} {K : List V} {p : Plan V} {bs : Bodies V}
    {s : Subtask V} {ss : List (Subtask V)} {G : List V} {C : Ctx V}
    (h : checkBodies S G (.cons K p bs) (s :: ss) C = true) :
    (∀ v ∈ K, v ∈ s.ins ∨ C.clean s.ins v = true) ∧
    (∃ D, check S (s.ins ++ G) p (C.enter s.ins K) = some D ∧ ∀ y ∈ s.outs, D.knows y = true) ∧
    checkBodies S G bs ss C = true := by
  rw [checkBodies] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hK, hp⟩, hbs⟩ := h
  refine ⟨hK, ?_, hbs⟩
  split at hp
  · simp at hp
  · exact ⟨_, ‹_›, List.all_eq_true.1 hp⟩

mutual
/-- If the known attributes of `C` are derivable from `Γ`, so are those a plan
adds. -/
theorem check_derives {S : Spec V} : ∀ (p : Plan V) {G : List V} {C D : Ctx V} {Γ : List V},
    check S G p C = some D → (∀ v, C.knows v = true → Derives S Γ v) →
    ∀ v, D.knows v = true → Derives S Γ v
  | .nil, _, C, D, Γ, h, hC => by
    rw [check] at h; cases h; exact hC
  | .snoc p r bs, _, C, D, Γ, h, hC => by
    obtain ⟨C', hp, hr, hi, hb, rfl⟩ := check_snoc h
    have hC' := check_derives p hp hC
    intro v hv
    rcases Ctx.knows_extend.1 hv with hv | hv
    · exact hC' v hv
    · exact .rel hr (fun a ha => hC' a (hi a ha)) (checkBodies_derives bs hb hC')
        (List.mem_filter.1 hv).1

theorem checkBodies_derives {S : Spec V} : ∀ (bs : Bodies V) {ss : List (Subtask V)}
    {G : List V} {C : Ctx V} {Γ : List V}, checkBodies S G bs ss C = true →
    (∀ v, C.knows v = true → Derives S Γ v) →
    ∀ s ∈ ss, ∀ y ∈ s.outs, Derives S (s.ins ++ Γ) y
  | .nil, [], _, _, _, _, _ => by simp
  | .nil, _ :: _, _, _, _, h, _ => by simp [checkBodies] at h
  | .cons _ _ _, [], _, _, _, h, _ => by simp [checkBodies] at h
  | .cons K p bs, s :: ss, _, C, Γ, h, hC => by
    obtain ⟨_, ⟨D, hp, ho⟩, hbs⟩ := checkBodies_cons h
    intro s' hs' y hy
    rcases List.mem_cons.1 hs' with rfl | hs'
    · refine check_derives p hp (fun v hv => ?_) y (ho y hy)
      rcases Ctx.knows_enter hv with hv | hv
      · exact .given (List.mem_append.2 (.inl hv))
      · exact (hC v hv).weaken (List.subset_append_right _ _)
    · exact checkBodies_derives bs hbs hC s' hs' y hy
end

theorem accepts_iff {S : Spec V} {G goals : List V} {p : Plan V} :
    accepts S G goals p = true ↔
      ∃ C, check S G p (Ctx.init G) = some C ∧ ∀ g ∈ goals, C.knows g = true := by
  unfold accepts; split <;> simp_all

/-- **Soundness of the checker.** The goals of an accepted plan are derivable. -/
theorem accepts_sound {S : Spec V} {G goals : List V} {p : Plan V}
    (h : accepts S G goals p = true) : ∀ g ∈ goals, Derives S G g := by
  obtain ⟨C, hp, hg⟩ := accepts_iff.1 h
  exact fun g hgg => check_derives p hp
    (fun v hv => .given (Ctx.knows_init.1 hv)) g (hg g hgg)

end SSP
