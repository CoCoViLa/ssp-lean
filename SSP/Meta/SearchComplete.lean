import SSP.Search
import SSP.Meta.CheckerSound

/-!
# The search is sound and complete

The search always ends, as it is a total function without a limit to choose.
Its plans are accepted by the checker, and it finds a plan for everything that
is derivable.

This is completeness of the search for the rules, not of the rules for
intuitionistic logic (see `SSP/Logic/Rules.lean`). The search can take
exponential time [Grigorenko2010, Remark 4.2, p. 42], as intuitionistic
propositional logic is PSPACE-complete [Statman1979].

## References

* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
* [Statman1979]: `papers/pdf/statman-1979-ipl-pspace.pdf`
-/

namespace SSP

variable {V : Type} [DecidableEq V]

/-! ## Counting missing attributes -/

theorem missing_le_length (U Γ : List V) : missing U Γ ≤ U.length := List.length_filter_le _ _

/-- When more is known, what is missing is a part of what was missing before. -/
theorem missing_filter (U : List V) {Γ Δ : List V} (h : Γ ⊆ Δ) :
    missing U Δ =
      ((U.filter fun u => !decide (u ∈ Γ)).filter fun u => !decide (u ∈ Δ)).length := by
  rw [missing, List.filter_filter]
  congr 1
  refine List.filter_congr fun u _ => ?_
  by_cases hu : u ∈ Γ
  · simp [hu, h hu]
  · simp [hu]

theorem missing_lt {U Γ Δ : List V} (h : Γ ⊆ Δ) {x : V} (hU : x ∈ U) (hΔ : x ∈ Δ) (hΓ : x ∉ Γ) :
    missing U Δ < missing U Γ := by
  rw [missing_filter U h]
  exact List.length_filter_lt_length_iff_exists.2
    ⟨x, List.mem_filter.2 ⟨hU, by simpa using hΓ⟩, by simpa using hΔ⟩

omit [DecidableEq V] in
theorem exists_not_mem {X G : List V} (h : ¬ X ⊆ G) : ∃ x ∈ X, x ∉ G := by
  change ¬ (∀ ⦃x⦄, x ∈ X → x ∈ G) at h
  simpa using h

omit [DecidableEq V] in
theorem mem_atoms_outs {S : Spec V} {r : Rel V} (hr : r ∈ S) {x : V} (hx : x ∈ r.outs) :
    x ∈ S.atoms := List.mem_flatMap.2 ⟨r, hr, List.mem_append.2 (.inl hx)⟩

omit [DecidableEq V] in
theorem mem_atoms_ins {S : Spec V} {r : Rel V} (hr : r ∈ S) {s : Subtask V} (hs : s ∈ r.subs)
    {x : V} (hx : x ∈ s.ins) : x ∈ S.atoms :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨s, hs, hx⟩))⟩

/-! ## What the parts of the search return -/

theorem next_some {sub : List V → Found V} {G : List V} {st : Found V} {S : Spec V} {r : Rel V}
    {bs : Bodies V} (h : next sub G st S = some (r, bs)) :
    r ∈ S ∧ ¬ r.outs ⊆ st.known ∧ r.ins ⊆ st.known ∧ bodiesFor sub G st r.subs = some bs := by
  induction S with
  | nil => simp [next] at h
  | cons q S ih =>
    rw [next] at h
    split at h
    · rename_i bs' hq
      cases h
      unfold applicable at hq
      split at hq
      · cases hq
      · split at hq
        · exact ⟨List.mem_cons_self, ‹_›, ‹_›, hq⟩
        · cases hq
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem next_none {sub : List V → Found V} {G : List V} {st : Found V} {S : Spec V}
    (h : next sub G st S = none) : ∀ r ∈ S, applicable sub G st r = none := by
  induction S with
  | nil => simp
  | cons q S ih =>
    rw [next] at h
    split at h
    · cases h
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · assumption
      · exact ih h r hr

theorem bodiesFor_isSome {sub : List V → Found V} {G : List V} {st : Found V} :
    ∀ {ss : List (Subtask V)}, (∀ s ∈ ss, s.outs ⊆ (bodyFor sub G st s.ins).known) →
    ∃ bs, bodiesFor sub G st ss = some bs
  | [], _ => ⟨_, rfl⟩
  | s :: ss, h => by
    obtain ⟨bs, hbs⟩ := bodiesFor_isSome (ss := ss) fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact ⟨_, by rw [bodiesFor, ite_eq_left (h s List.mem_cons_self), hbs]⟩

/-! ## Soundness: the checker accepts what the search returns -/

/-- The checker accepts the plan, and it knows the same attributes. The given
attributes `G` still depend on themselves only. -/
def Good (S : Spec V) (G : List V) (st : Found V) : Prop :=
  ∃ C, check S G st.plan (Ctx.init G) = some C ∧ (∀ v, C.knows v = true ↔ v ∈ st.known) ∧
    ∀ g ∈ G, C g = some [g]

theorem good_init (S : Spec V) (G : List V) : Good S G ⟨G, .nil⟩ :=
  ⟨Ctx.init G, by rw [check], fun _ => Ctx.knows_init, fun g hg => by simp [Ctx.init, hg]⟩

/-- A body that captures the given attributes starts with these and its inputs. -/
theorem enter_eq_init {G : List V} {C : Ctx V} (h : ∀ g ∈ G, C g = some [g]) (X : List V) :
    C.enter X G = Ctx.init (X ++ G) := by
  funext v
  unfold Ctx.enter Ctx.init
  by_cases hX : v ∈ X
  · simp [hX]
  · by_cases hG : v ∈ G
    · simp [hX, hG, h v hG]
    · simp [hX, hG]

theorem init_congr {G G' : List V} (h : ∀ v, v ∈ G ↔ v ∈ G') : Ctx.init G = Ctx.init G' := by
  funext v; simp [Ctx.init, h v]

mutual
/-- The order of the given attributes does not matter. -/
theorem check_congr {S : Spec V} : ∀ (p : Plan V) {G G' : List V} (C : Ctx V),
    (∀ v, v ∈ G ↔ v ∈ G') → check S G p C = check S G' p C
  | .nil, _, _, _, _ => by rw [check, check]
  | .snoc p r bs, _, _, C, h => by
    rw [check, check, check_congr p C h]
    simp only [h, checkBodies_congr bs _ _ h]

theorem checkBodies_congr {S : Spec V} : ∀ (bs : Bodies V) (ss : List (Subtask V))
    {G G' : List V} (C : Ctx V), (∀ v, v ∈ G ↔ v ∈ G') →
    checkBodies S G bs ss C = checkBodies S G' bs ss C
  | .nil, [], _, _, _, _ => by rw [checkBodies, checkBodies]
  | .nil, _ :: _, _, _, _, _ => by simp [checkBodies]
  | .cons _ _ _, [], _, _, _, _ => by simp [checkBodies]
  | .cons K p bs, s :: ss, G, G', C, h => by
    have hs : ∀ v, v ∈ s.ins ++ G ↔ v ∈ s.ins ++ G' := fun v => by
      rw [List.mem_append, h v, ← List.mem_append]
    rw [checkBodies, checkBodies, checkBodies_congr bs ss C h, check_congr p _ hs]
end

theorem bodyFor_good {S : Spec V} {sub : List V → Found V} {G : List V} {st : Found V}
    (hsub : ∀ G', Good S G' (sub G')) (hst : Good S G st) (X : List V) :
    Good S (X ++ G) (bodyFor sub G st X) := by
  unfold bodyFor
  split
  · rename_i hX
    have hmem : ∀ v, v ∈ G ↔ v ∈ X ++ G := fun v =>
      ⟨fun h => List.mem_append.2 (.inr h), fun h => (List.mem_append.1 h).elim (@hX v) id⟩
    obtain ⟨C, h1, h2, h3⟩ := hst
    exact ⟨C, by rw [← init_congr hmem, ← check_congr _ _ hmem]; exact h1, h2, fun g hg => h3 g ((hmem g).2 hg)⟩
  · exact hsub _

theorem bodiesFor_checks {S : Spec V} {sub : List V → Found V} {G : List V} {st : Found V}
    (hsub : ∀ G', Good S G' (sub G')) (hst : Good S G st) {C : Ctx V}
    (hC : ∀ g ∈ G, C g = some [g]) :
    ∀ {ss : List (Subtask V)} {bs : Bodies V}, bodiesFor sub G st ss = some bs →
    checkBodies S G bs ss C = true
  | [], bs, h => by rw [bodiesFor] at h; cases h; rw [checkBodies]
  | s :: ss, bs, h => by
    rw [bodiesFor] at h
    split at h
    · rename_i ho
      split at h
      · cases h
      · rename_i bs' hbs'
        cases h
        obtain ⟨D, hD, hk, _⟩ := bodyFor_good hsub hst s.ins
        rw [checkBodies, enter_eq_init hC, hD, bodiesFor_checks hsub hst hC hbs']
        simp only [Bool.and_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]
        refine ⟨fun g hg => ?_, fun y hy => (hk y).2 (ho hy)⟩
        by_cases hgX : g ∈ s.ins
        · exact .inl hgX
        · right; simp [Ctx.clean, hC g hg, hgX]
    · cases h

theorem loop_good {S : Spec V} {sub : List V → Found V} {G : List V}
    (hsub : ∀ G', Good S G' (sub G')) : ∀ (k : Nat) {st : Found V}, Good S G st →
    Good S G (loop S sub G k st)
  | 0, _, h => h
  | k + 1, st, h => by
    rw [loop]
    split
    · exact h
    · rename_i r bs hn
      apply loop_good hsub k
      obtain ⟨hr, _, hi, hbs⟩ := next_some hn
      obtain ⟨C, h1, h2, h3⟩ := id h
      refine ⟨_, by
        rw [check, h1]
        simp only []
        rw [ite_eq_left ⟨hr, List.all_eq_true.2 fun a ha => (h2 a).2 (hi ha),
          bodiesFor_checks hsub h h3 hbs⟩], fun v => ?_, fun g hg => ?_⟩
      · rw [Ctx.knows_extend, List.mem_filter, List.mem_append, ← h2]
        by_cases hv : v ∈ G
        · simp [Ctx.knows, h3 v hv]
        · simp [hv, or_comm]
      · simp [Ctx.extend, h3 g hg]

theorem searchN_good (S : Spec V) : ∀ (n : Nat) (G : List V), Good S G (searchN S n G)
  | 0, G => good_init S G
  | n + 1, G => loop_good (searchN_good S n) _ (good_init S G)

/-! ## Completeness: the search finds everything that is derivable -/

theorem loop_mono {S : Spec V} {sub : List V → Found V} {G : List V} :
    ∀ (k : Nat) (st : Found V), st.known ⊆ (loop S sub G k st).known
  | 0, _ => List.Subset.refl _
  | k + 1, st => by
    rw [loop]
    split
    · exact List.Subset.refl _
    · exact fun x hx => loop_mono k _ (List.mem_append.2 (.inr hx))

/-- A step computes an attribute that was missing, so fewer are missing after it. -/
theorem next_decreases {sub : List V → Found V} {G : List V} {st : Found V} {S : Spec V}
    {r : Rel V} {bs : Bodies V} (hn : next sub G st S = some (r, bs)) :
    missing S.atoms (r.outs ++ st.known) < missing S.atoms st.known := by
  obtain ⟨hr, ho, _⟩ := next_some hn
  obtain ⟨x, hx, hxk⟩ := exists_not_mem ho
  exact missing_lt (List.subset_append_right _ _) (mem_atoms_outs hr hx)
    (List.mem_append.2 (.inl hx)) hxk

/-- With enough steps, the loop ends only when no relation can be applied. -/
theorem loop_done {S : Spec V} {sub : List V → Found V} {G : List V} :
    ∀ (k : Nat) (st : Found V), missing S.atoms st.known ≤ k →
    next sub G (loop S sub G k st) S = none
  | 0, st, h => by
    rw [loop]
    cases hn : next sub G st S with
    | none => rfl
    | some q =>
      have := next_decreases (r := q.1) (bs := q.2) hn
      omega
  | k + 1, st, h => by
    rw [loop]
    split
    · assumption
    · rename_i r bs hn
      apply loop_done k
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (next_decreases hn) h)

theorem searchN_complete {S : Spec V} : ∀ (n : Nat) {G : List V}, missing S.atoms G < n →
    ∀ (Γ : List V) (g : V), Derives S Γ g → Γ ⊆ G → g ∈ (searchN S n G).known
  | 0, _, h => by omega
  | n + 1, G, h => by
    intro Γ g hd
    have hG : G ⊆ (searchN S (n + 1) G).known := loop_mono _ (⟨G, .nil⟩ : Found V)
    have hdone : next (searchN S n) G (searchN S (n + 1) G) S = none :=
      loop_done _ _ (missing_le_length _ _)
    induction hd with
    | given hv => exact fun hs => hG (hs hv)
    | @rel Γ r b hr _ hsubs hb ihi ihs =>
      intro hs
      apply Classical.byContradiction
      intro hbk
      have hap := next_none hdone r hr
      unfold applicable at hap
      have hin : r.ins ⊆ (searchN S (n + 1) G).known := fun a ha => ihi a ha hs
      rw [ite_eq_right (fun hsub => hbk (hsub hb)), ite_eq_left hin] at hap
      obtain ⟨bs, hbs⟩ := bodiesFor_isSome (sub := searchN S n) (G := G)
        (st := searchN S (n + 1) G) (ss := r.subs) (fun s hsr y hy => by
          unfold bodyFor
          split
          · rename_i hX
            exact ihs s hsr y hy fun x hx => (List.mem_append.1 hx).elim (@hX x) (@hs x)
          · rename_i hX
            obtain ⟨x, hx, hxG⟩ := exists_not_mem hX
            have := missing_lt (List.subset_append_right s.ins G) (mem_atoms_ins hr hsr hx)
              (List.mem_append.2 (.inl hx)) hxG
            refine searchN_complete n (by omega) _ _ (hsubs s hsr y hy) fun x hx => ?_
            exact (List.mem_append.1 hx).elim (fun h => List.mem_append.2 (.inl h))
              (fun h => List.mem_append.2 (.inr (hs h))))
      rw [hbs] at hap
      cases hap

/-- The search finds exactly what is derivable. -/
theorem mem_search {S : Spec V} {G : List V} {g : V} :
    g ∈ (search S G).known ↔ Derives S G g := by
  constructor
  · intro h
    obtain ⟨C, h1, h2, _⟩ := searchN_good S (S.atoms.length + 1) G
    exact check_derives _ h1 (fun v hv => .given (Ctx.knows_init.1 hv)) g ((h2 g).2 h)
  · intro h
    exact searchN_complete _ (Nat.lt_succ_of_le (missing_le_length _ _)) _ _ h (List.Subset.refl _)

/-- Derivability is decidable, by running the search. -/
instance (S : Spec V) (G : List V) (g : V) : Decidable (Derives S G g) :=
  decidable_of_iff _ mem_search

/-- **The checker accepts every plan that the search returns.** -/
theorem solve_accepts {S : Spec V} {G goals : List V} {p : Plan V}
    (h : solve S G goals = some p) : accepts S G goals p = true := by
  unfold solve at h
  split at h
  · rename_i hg
    cases h
    obtain ⟨C, h1, h2, _⟩ := searchN_good S (S.atoms.length + 1) G
    exact accepts_iff.2 ⟨C, h1, fun g hgg => (h2 g).2 (hg hgg)⟩
  · cases h

/-- **The search finds a plan whenever the goals are derivable.** -/
theorem solve_complete {S : Spec V} {G goals : List V} (h : ∀ g ∈ goals, Derives S G g) :
    ∃ p, solve S G goals = some p :=
  ⟨_, by unfold solve; exact ite_eq_left fun g hg => mem_search.2 (h g hg)⟩

/-- **Recomputing loses nothing.** Goals are derivable exactly if there is an
accepted plan for them, although bodies may capture only values that do not
depend on their inputs. -/
theorem derivable_iff_accepted {S : Spec V} {G goals : List V} :
    (∀ g ∈ goals, Derives S G g) ↔ ∃ p, accepts S G goals p = true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := solve_complete h
    exact ⟨p, solve_accepts hp⟩
  · rintro ⟨p, hp⟩
    exact accepts_sound hp

end SSP
