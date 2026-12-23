import SSP.Core.Eval
import SSP.Meta.CheckerSound

/-!
# What an accepted plan computes

A specification says how attributes are related, so the values a plan computes
should be the values the relations demand, whichever plan is used.

A *model* gives, for each set `G` of given attributes, the valuations that
satisfy the relations when `G` is given. A relation with subtasks refers to
the valuations with the subtask's inputs given as well: a function is a right
realization of `[X -> Y]` if it maps the values of `X` to the values of `Y` in
every such valuation that agrees on the other given attributes. Nothing is
asked of it for inputs that no valuation allows.

In [MintsTyugu1982Justification, §4, p. 224] `A(t)` says that `t` is the right
value of the attribute `a`, and `f` realizes `A → B` if it maps right values to
right values (formula 6). `IsModel` follows this, but a valuation gives each
attribute one value, while `A` may hold for several.

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
-/

namespace SSP

variable {V α : Type} [DecidableEq V]

/-- For each set of given attributes, the valuations that satisfy the relations. -/
abbrev Family (V α : Type) := List V → (V → α) → Prop

/-- `fs` realize the subtasks `ss` for the valuation `τ` with `G` given. -/
def Realizes (M : Family V α) (G : List V) (τ : V → α) : List (Subtask V) → List (Fn α) → Prop
  | [], [] => True
  | s :: ss, f :: fs =>
    (∀ τ', M (s.ins ++ G) τ' → (∀ g ∈ G, g ∉ s.ins → τ' g = τ g) →
      f (s.ins.map τ') = some (s.outs.map τ')) ∧ Realizes M G τ ss fs
  | _, _ => False

/-- In every valuation of `M`, each method computes the outputs of its relation
from the inputs and any right realizations of the subtasks. -/
def IsModel (I : Interp V α) (S : Spec V) (M : Family V α) : Prop :=
  ∀ G τ, M G τ → ∀ r ∈ S, ∀ fs, Realizes M G τ r.subs fs →
    I r fs (r.ins.map τ) = some (r.outs.map τ)

/-- The given attributes `L` alone determine the value of `v` that `τ` gives. -/
def Fixes (M : Family V α) (τ : V → α) (L : List V) (v : V) : Prop :=
  ∀ G' τ', M G' τ' → L ⊆ G' → (∀ l ∈ L, τ' l = τ l) → τ' v = τ v

/-- Known attributes have the values of `τ`, and each value is fixed by given
attributes that it depends on. -/
structure Agrees (M : Family V α) (G : List V) (τ : V → α) (C : Ctx V) (σ : Store V α) : Prop where
  known : ∀ v D, C v = some D →
    σ v = some (τ v) ∧ ∃ L, L ⊆ D ∧ L ⊆ G ∧ Fixes M τ L v
  unknown : ∀ v, C v = none → σ v = none

omit [DecidableEq V] in
theorem Fixes.mono {M : Family V α} {τ : V → α} {L L' : List V} {v : V}
    (h : Fixes M τ L v) (hs : L ⊆ L') : Fixes M τ L' v :=
  fun G' τ' hM hL hτ => h G' τ' hM (fun _ hx => hL (hs hx)) (fun l hl => hτ l (hs hl))

theorem lookup_zip_map {X : List V} {τ : V → α} {v : V} (hv : v ∈ X) :
    (X.zip (X.map τ)).lookup v = some (τ v) := by
  induction X with
  | nil => simp at hv
  | cons x X ih =>
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hx : v = x
    · subst hx; simp
    · have : (v == x) = false := by simpa using hx
      rw [this]
      exact ih ((List.mem_cons.1 hv).resolve_left hx)

theorem lookup_zip_none {X : List V} {as : List α} {v : V} (hv : v ∉ X) :
    (X.zip as).lookup v = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have hx : v ≠ p.1 := fun e => hv (e.symm ▸ (List.of_mem_zip hp).1)
  simpa using hx

omit [DecidableEq V] in
theorem read_eq_map {σ : Store V α} {τ : V → α} : ∀ {vs : List V},
    (∀ v ∈ vs, σ v = some (τ v)) → σ.read vs = some (vs.map τ)
  | [], _ => rfl
  | v :: vs, h => by
    have := read_eq_map (σ := σ) (τ := τ) (vs := vs) fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp [Store.read, h v List.mem_cons_self, this]

/-- Some of the attributes `L` fix `v`, and `v` depends on them. -/
def FixedIn (M : Family V α) (τ : V → α) (C : Ctx V) (L : List V) (v : V) : Prop :=
  ∃ L', L' ⊆ L ∧ L' ⊆ C.deps [v] ∧ Fixes M τ L' v

omit [DecidableEq V] in
theorem FixedIn.fixes {M : Family V α} {τ : V → α} {C : Ctx V} {L : List V} {v : V}
    (h : FixedIn M τ C L v) : Fixes M τ L v := by
  obtain ⟨L', hs, _, h⟩ := h
  exact h.mono hs

omit [DecidableEq V] in
theorem FixedIn.mono {M : Family V α} {τ : V → α} {C : Ctx V} {L L' : List V} {v : V}
    (h : FixedIn M τ C L v) (hs : L ⊆ L') : FixedIn M τ C L' v := by
  obtain ⟨L₀, h₁, h₂, h₃⟩ := h
  exact ⟨L₀, fun _ hx => hs (h₁ hx), h₂, h₃⟩

omit [DecidableEq V] in
/-- One set of given attributes fixes all of the known attributes `vs`. -/
theorem Agrees.fixes_all {M : Family V α} {G : List V} {τ : V → α} {C : Ctx V} {σ : Store V α}
    (h : Agrees M G τ C σ) : ∀ {vs : List V}, (∀ v ∈ vs, C.knows v = true) →
    ∃ L, L ⊆ C.deps vs ∧ L ⊆ G ∧ ∀ v ∈ vs, FixedIn M τ C L v
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | v :: vs, hk => by
    obtain ⟨L, hLD, hLG, hL⟩ := h.fixes_all (vs := vs) fun w hw => hk w (List.mem_cons_of_mem _ hw)
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (hk v List.mem_cons_self)
    obtain ⟨_, L', hLD', hLG', hL'⟩ := h.known v D hD
    refine ⟨L' ++ L, ?_, ?_, ?_⟩
    · intro x hx
      unfold Ctx.deps
      rw [List.flatMap_cons, List.mem_append]
      rcases List.mem_append.1 hx with hx | hx
      · left; simpa [hD] using hLD' hx
      · exact .inr (hLD hx)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hLG' hx
      · exact hLG hx
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨L', List.subset_append_left _ _, by simpa [Ctx.deps, hD] using hLD', hL'⟩
      · exact (hL w hw).mono (List.subset_append_right _ _)

/-- Entering a body: the captured values stay right for every valuation `τ''`
of the body that agrees with `τ` on the attributes that fix them. -/
theorem Agrees.enter {M : Family V α} {G G' : List V} {τ τ' : V → α} {C : Ctx V} {σ : Store V α}
    (h : Agrees M G τ C σ) {X K : List V} (hM : M (X ++ G') τ')
    (hK : ∀ v ∈ K, v ∈ X ∨ C.clean X v = true)
    {L₀ : List V} (hLG₀ : L₀ ⊆ G') (hLτ₀ : ∀ l ∈ L₀, l ∉ X → τ' l = τ l)
    (hL : ∀ v ∈ K, v ∉ X → FixedIn M τ C L₀ v) :
    Agrees M (X ++ G') τ' (C.enter X K) (σ.enter X K (X.map τ')) where
  known v D hD := by
    unfold Ctx.enter at hD
    unfold Store.enter
    by_cases hX : v ∈ X
    · rw [ite_eq_left hX] at hD ⊢
      cases hD
      exact ⟨lookup_zip_map hX, [v], List.Subset.refl _,
        fun x hx => List.mem_append.2 (.inl (List.mem_singleton.1 hx ▸ hX)),
        fun _ _ _ _ hl => hl v List.mem_cons_self⟩
    · rw [ite_eq_right hX] at hD ⊢
      by_cases hv : v ∈ K
      · rw [ite_eq_left hv] at hD ⊢
        obtain ⟨L, hLL, hLD, hfix⟩ := hL v hv hX
        have hLD : L ⊆ D := by simpa [Ctx.deps, hD] using hLD
        have hclean := (hK v hv).resolve_left hX
        have hLX : ∀ l ∈ L, l ∉ X := by
          intro l hl
          simp only [Ctx.clean, hD, List.all_eq_true, decide_eq_true_eq] at hclean
          exact hclean l (hLD hl)
        have hLτ : ∀ l ∈ L, τ' l = τ l := fun l hl => hLτ₀ l (hLL hl) (hLX l hl)
        have hLG : L ⊆ X ++ G' := fun _ hx => List.mem_append.2 (.inr (hLG₀ (hLL hx)))
        have hval : τ' v = τ v := hfix _ _ hM hLG hLτ
        refine ⟨by rw [(h.known v D hD).1, hval], L, hLD, hLG, ?_⟩
        intro G'' τ'' hM'' hL'' hτ''
        rw [hval]
        exact hfix G'' τ'' hM'' hL'' fun l hl => (hτ'' l hl).trans (hLτ l hl)
      · rw [ite_eq_right hv] at hD; cases hD
  unknown v hv := by
    unfold Ctx.enter at hv
    unfold Store.enter
    by_cases hX : v ∈ X
    · rw [ite_eq_left hX] at hv; cases hv
    · rw [ite_eq_right hX] at hv ⊢
      by_cases hvK : v ∈ K
      · rw [ite_eq_left hvK] at hv ⊢; exact h.unknown v hv
      · rw [ite_eq_right hvK]

/-- A step: the new attributes `outs` get the values of `τ`, which the given
attributes `L` fix. -/
theorem Agrees.assign {M : Family V α} {G : List V} {τ : V → α} {C : Ctx V} {σ : Store V α}
    (h : Agrees M G τ C σ) {outs T L : List V} (hLT : L ⊆ T) (hLG : L ⊆ G)
    (hL : ∀ v ∈ outs, Fixes M τ L v) :
    Agrees M G τ (C.extend outs T) (σ.assign outs (outs.map τ)) where
  known v D hD := by
    unfold Ctx.extend at hD
    unfold Store.assign
    cases hv : C v with
    | some D' =>
      rw [hv] at hD; cases hD
      obtain ⟨h1, h2⟩ := h.known v _ hv
      exact ⟨by rw [h1], h2⟩
    | none =>
      rw [hv] at hD
      rw [h.unknown v hv]
      by_cases ho : v ∈ outs
      · rw [ite_eq_left ho] at hD; cases hD
        exact ⟨lookup_zip_map ho, L, fun x hx => List.mem_cons_of_mem _ (hLT hx), hLG, hL v ho⟩
      · rw [ite_eq_right ho] at hD; cases hD
  unknown v hv := by
    unfold Ctx.extend at hv
    unfold Store.assign
    cases hv' : C v with
    | some D' => rw [hv'] at hv; cases hv
    | none =>
      rw [hv'] at hv
      rw [h.unknown v hv']
      by_cases ho : v ∈ outs
      · rw [ite_eq_left ho] at hv; cases hv
      · exact lookup_zip_none ho

theorem captured_known {S : Spec V} : ∀ (bs : Bodies V) {ss : List (Subtask V)} {C : Ctx V},
    checkBodies S bs ss C = true → ∀ v ∈ captured bs ss, C.knows v = true
  | .nil, _, _, _ => by simp [captured]
  | .cons _ _ _, [], _, _ => by simp [captured]
  | .cons K p bs, s :: ss, C, h => by
    obtain ⟨hK, _, hbs⟩ := checkBodies_cons h
    intro v hv
    rw [captured] at hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨hvK, hvX⟩ := List.mem_filter.1 hv
      have := (hK v hvK).resolve_left (by simpa using hvX)
      unfold Ctx.clean at this
      unfold Ctx.knows
      split at this <;> simp_all
    · exact captured_known bs hbs v hv

mutual
theorem eval_agrees {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M) :
    ∀ (p : Plan V) {C D : Ctx V} {G : List V} {τ : V → α} {σ : Store V α},
    check S p C = some D → M G τ → Agrees M G τ C σ →
    ∃ σ', eval I p σ = some σ' ∧ Agrees M G τ D σ'
  | .nil, C, D, G, τ, σ, h, _, hC => by
    rw [check] at h; cases h; exact ⟨σ, by rw [eval], hC⟩
  | .snoc p r bs, C, D, G, τ, σ, h, hM, hC => by
    obtain ⟨C', hp, hr, hi, hb, rfl⟩ := check_snoc h
    obtain ⟨σ', hσ', hC'⟩ := eval_agrees hS p hp hM hC
    -- the attributes the step reads, directly or in its bodies
    have hk : ∀ v ∈ r.ins ++ captured bs r.subs, C'.knows v = true := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hi v hv
      · exact captured_known bs hb v hv
    obtain ⟨L, hLD, hLG, hL⟩ := hC'.fixes_all hk
    have hread : σ'.read r.ins = some (r.ins.map τ) := read_eq_map fun v hv => by
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (hi v hv)
      exact (hC'.known v D hD).1
    -- the bodies are right for every valuation that agrees with `τ` on `L`
    have hF : ∀ G' τ', M G' τ' → L ⊆ G' → (∀ l ∈ L, τ' l = τ l) →
        I r (evalBodies I bs r.subs σ') (r.ins.map τ) = some (r.outs.map τ') := by
      intro G' τ' hM' hLG' hLτ'
      have hins : r.ins.map τ = r.ins.map τ' := List.map_congr_left fun v hv =>
        ((hL v (List.mem_append.2 (.inl hv))).fixes G' τ' hM' hLG' hLτ').symm
      rw [hins]
      exact hS G' τ' hM' r hr _ (evalBodies_realizes hS bs hb hC' hLG' hLτ'
        fun v hv => hL v (List.mem_append.2 (.inr hv)))
    have hres := hF G τ hM hLG fun _ _ => rfl
    refine ⟨σ'.assign r.outs (r.outs.map τ), by rw [eval]; simp [hσ', hread, hres],
      hC'.assign hLD hLG fun v ho G' τ' hM' hLG' hLτ' => ?_⟩
    exact List.map_inj_left.1 (Option.some.inj ((hF G' τ' hM' hLG' hLτ').symm.trans hres)) v ho

theorem evalBodies_realizes {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M) :
    ∀ (bs : Bodies V) {ss : List (Subtask V)} {C : Ctx V} {G G' L : List V} {τ τ' : V → α}
    {σ : Store V α}, checkBodies S bs ss C = true → Agrees M G τ C σ →
    L ⊆ G' → (∀ l ∈ L, τ' l = τ l) → (∀ v ∈ captured bs ss, FixedIn M τ C L v) →
    Realizes M G' τ' ss (evalBodies I bs ss σ)
  | .nil, [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [evalBodies, Realizes]
  | .nil, _ :: _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkBodies] at h
  | .cons _ _ _, [], _, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkBodies] at h
  | .cons K p bs, s :: ss, C, G, G', L, τ, τ', σ, h, hC, hLG', hLτ', hfix => by
    obtain ⟨hK, ⟨D, hp, ho⟩, hbs⟩ := checkBodies_cons h
    rw [evalBodies]
    refine ⟨fun τ'' hM'' hG' => ?_, evalBodies_realizes hS bs hbs hC hLG' hLτ' fun v hv =>
      hfix v (by rw [captured]; exact List.mem_append.2 (.inr hv))⟩
    have henter := hC.enter (X := s.ins) (K := K) hM'' hK hLG'
      (fun l hl hlX => (hG' l (hLG' hl) hlX).trans (hLτ' l hl))
      (fun v hv hvX => hfix v (by
        rw [captured]; exact List.mem_append.2 (.inl (List.mem_filter.2 ⟨hv, by simpa using hvX⟩))))
    obtain ⟨σ', hσ', hD⟩ := eval_agrees hS p hp hM'' henter
    have hread : σ'.read s.outs = some (s.outs.map τ'') := read_eq_map fun y hy => by
      obtain ⟨_, hT⟩ := Option.isSome_iff_exists.1 (ho y hy)
      exact (hD.known y _ hT).1
    simp [hσ', hread]
end

theorem Agrees.init {M : Family V α} (G : List V) (τ : V → α) :
    Agrees M G τ (Ctx.init G) (Store.init G τ) where
  known v D hD := by
    unfold Ctx.init at hD
    unfold Store.init
    split at hD
    · rename_i hv
      cases hD
      exact ⟨by rw [ite_eq_left hv], [v], List.Subset.refl _, fun x hx => List.mem_singleton.1 hx ▸ hv,
        fun _ _ _ _ hl => hl v List.mem_cons_self⟩
    · cases hD
  unknown v hv := by
    unfold Ctx.init at hv
    unfold Store.init
    split at hv <;> simp_all

/-- **Meaning of accepted plans.** Run on the given values of a valuation that
satisfies the specification, an accepted plan gives each goal the value it has
in that valuation. -/
theorem accepts_correct {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M)
    {G goals : List V} {p : Plan V} (h : accepts S G goals p = true) {τ : V → α} (hτ : M G τ) :
    ∃ σ, eval I p (Store.init G τ) = some σ ∧ ∀ g ∈ goals, σ g = some (τ g) := by
  obtain ⟨C, hp, hg⟩ := accepts_iff.1 h
  obtain ⟨σ, hσ, hC⟩ := eval_agrees hS p hp hτ (Agrees.init G τ)
  refine ⟨σ, hσ, fun g hgg => ?_⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (hg g hgg)
  exact (hC.known g D hD).1

/-- **Any two accepted plans agree** on the goals, whichever relations they use. -/
theorem accepts_agree {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M)
    {G goals : List V} {p q : Plan V} (hp : accepts S G goals p = true)
    (hq : accepts S G goals q = true) {τ : V → α} (hτ : M G τ) :
    ∃ σ₁ σ₂, eval I p (Store.init G τ) = some σ₁ ∧ eval I q (Store.init G τ) = some σ₂ ∧
      ∀ g ∈ goals, σ₁ g = σ₂ g := by
  obtain ⟨σ₁, h₁, hg₁⟩ := accepts_correct hS hp hτ
  obtain ⟨σ₂, h₂, hg₂⟩ := accepts_correct hS hq hτ
  exact ⟨σ₁, σ₂, h₁, h₂, fun g hg => (hg₁ g hg).trans (hg₂ g hg).symm⟩

end SSP
