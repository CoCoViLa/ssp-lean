import SSP.Core.Eval
import SSP.Meta.CheckerSound

/-!
# What an accepted plan computes

A specification says how attributes are related, so the values a plan computes
should be the values the relations demand, whichever plan is used.

A *model* gives, for each set `G` of given attributes, the valuations that
satisfy the relations when `G` is given. A given value counts even if a relation
computes another one, so a relation is asked only about its outputs that are not
given. A relation with subtasks refers to the valuations with the subtask's inputs
given as well: a function is a right realization of `[X -> Y]` if it maps the values
of `X` to the values of `Y` in every such valuation that agrees on the other given
attributes. Nothing is asked of it for inputs that no valuation allows.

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

/-- `res` has the values of `τ` for the attributes `outs` that are not given. -/
def Gives (G : List V) (τ : V → α) (outs : List V) (res : Option (List α)) : Prop :=
  ∃ as, res = some as ∧ ∀ v ∈ outs, v ∉ G → (outs.zip as).lookup v = some (τ v)

/-- In every valuation of `M`, each method computes the outputs of its relation
that are not given, from the inputs and any right realizations of the subtasks. -/
def IsModel (I : Interp V α) (S : Spec V) (M : Family V α) : Prop :=
  ∀ G τ, M G τ → ∀ r ∈ S, ∀ fs, Realizes M G τ r.subs fs →
    Gives G τ r.outs (I r fs (r.ins.map τ))

/-- On the attributes `D`, the same are given in `G'` as in `G`, with the same values. -/
def Like (D G : List V) (τ : V → α) (G' : List V) (τ' : V → α) : Prop :=
  ∀ d ∈ D, (d ∈ G' ↔ d ∈ G) ∧ (d ∈ G → τ' d = τ d)

/-- What is given of the attributes `D` determines the value of `v` that `τ` gives. -/
def Fixes (M : Family V α) (G : List V) (τ : V → α) (D : List V) (v : V) : Prop :=
  ∀ G' τ', M G' τ' → Like D G τ G' τ' → τ' v = τ v

/-- Known attributes have the values of `τ`, and what they depend on fixes them. A
given attribute that is not known can have a value, but nothing uses it. -/
structure Agrees (M : Family V α) (G : List V) (τ : V → α) (C : Ctx V) (σ : Store V α) : Prop where
  known : ∀ v D, C v = some D → σ v = some (τ v) ∧ Fixes M G τ D v
  unknown : ∀ v, C v = none → v ∉ G → σ v = none

omit [DecidableEq V] in
theorem Like.mono {D D' G G' : List V} {τ τ' : V → α} (h : Like D G τ G' τ') (hs : D' ⊆ D) :
    Like D' G τ G' τ' := fun d hd => h d (hs hd)

omit [DecidableEq V] in
theorem Like.trans {D G G' G'' : List V} {τ τ' τ'' : V → α} (h : Like D G τ G' τ')
    (h' : Like D G' τ' G'' τ'') : Like D G τ G'' τ'' := fun d hd =>
  ⟨(h' d hd).1.trans (h d hd).1, fun hG =>
    ((h' d hd).2 ((h d hd).1.2 hG)).trans ((h d hd).2 hG)⟩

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

theorem gives_map {G : List V} {τ : V → α} {outs : List V} {res : Option (List α)}
    (h : res = some (outs.map τ)) : Gives G τ outs res :=
  ⟨_, h, fun _ hv _ => lookup_zip_map hv⟩

omit [DecidableEq V] in
theorem Ctx.subset_deps {C : Ctx V} {vs : List V} {v : V} (hv : v ∈ vs) {D : List V}
    (hD : C v = some D) : D ⊆ C.deps vs := fun x hx =>
  List.mem_flatMap.2 ⟨v, hv, by simpa [hD] using hx⟩

/-- Entering a body: the captured values are right for every valuation `τ'` of the
body in which what they depend on is given as outside. -/
theorem Agrees.enter {M : Family V α} {G G' : List V} {τ τ' : V → α} {C : Ctx V} {σ : Store V α}
    (h : Agrees M G τ C σ) {X K : List V} (hM : M (X ++ G') τ')
    (hK : ∀ v ∈ K, v ∈ X ∨ C.clean X v = true)
    (hL : ∀ v ∈ K, v ∉ X → ∀ D, C v = some D → (∀ d ∈ D, d ∉ X) → Like D G τ (X ++ G') τ') :
    Agrees M (X ++ G') τ' (C.enter X K) (σ.enter X K (X.map τ')) where
  known v D hD := by
    unfold Ctx.enter at hD
    unfold Store.enter
    by_cases hX : v ∈ X
    · rw [ite_eq_left hX] at hD ⊢
      cases hD
      exact ⟨lookup_zip_map hX, fun _ _ _ hl =>
        (hl v List.mem_cons_self).2 (List.mem_append.2 (.inl hX))⟩
    · rw [ite_eq_right hX] at hD ⊢
      by_cases hv : v ∈ K
      · rw [ite_eq_left hv] at hD ⊢
        have hclean := (hK v hv).resolve_left hX
        simp only [Ctx.clean, hD, List.all_eq_true, decide_eq_true_eq] at hclean
        have hl := hL v hv hX D hD hclean
        obtain ⟨hσ, hfix⟩ := h.known v D hD
        have hval : τ' v = τ v := hfix _ _ hM hl
        exact ⟨by rw [hσ, hval], fun G'' τ'' hM'' hl'' =>
          (hfix G'' τ'' hM'' (hl.trans hl'')).trans hval.symm⟩
      · rw [ite_eq_right hv] at hD; cases hD
  unknown v hv _ := by
    unfold Ctx.enter at hv
    unfold Store.enter
    by_cases hX : v ∈ X
    · rw [ite_eq_left hX] at hv; cases hv
    · rw [ite_eq_right hX] at hv ⊢
      by_cases hvK : v ∈ K
      · have := (hK v hvK).resolve_left hX
        rw [ite_eq_left hvK] at hv
        simp [Ctx.clean, hv] at this
      · rw [ite_eq_right hvK]

/-- A step: the new attributes among `outs` get the values of `τ`, which `T` fixes.
Those that are given stay unknown. -/
theorem Agrees.assign {M : Family V α} {G : List V} {τ : V → α} {C : Ctx V} {σ : Store V α}
    (h : Agrees M G τ C σ) {outs T : List V} {as : List α}
    {new : List V} (hn : ∀ v, v ∈ new ↔ v ∈ outs ∧ v ∉ G)
    (hv : ∀ v ∈ new, (outs.zip as).lookup v = some (τ v))
    (hL : ∀ v ∈ new, Fixes M G τ (v :: T) v) :
    Agrees M G τ (C.extend new T) (σ.assign outs as) where
  known v D hD := by
    unfold Ctx.extend at hD
    unfold Store.assign
    cases hC : C v with
    | some D' =>
      rw [hC] at hD; cases hD
      obtain ⟨h1, h2⟩ := h.known v _ hC
      exact ⟨by rw [h1], h2⟩
    | none =>
      rw [hC] at hD
      by_cases ho : v ∈ new
      · rw [ite_eq_left ho] at hD; cases hD
        rw [h.unknown v hC ((hn v).1 ho).2]
        exact ⟨hv v ho, hL v ho⟩
      · rw [ite_eq_right ho] at hD; cases hD
  unknown v hC hG := by
    unfold Ctx.extend at hC
    unfold Store.assign
    cases hC' : C v with
    | some D' => rw [hC'] at hC; cases hC
    | none =>
      rw [hC'] at hC
      rw [h.unknown v hC' hG]
      by_cases ho : v ∈ outs
      · rw [ite_eq_left ((hn v).2 ⟨ho, hG⟩)] at hC; cases hC
      · exact lookup_zip_none ho

mutual
/-- `H` are the given attributes the plan was checked with. Of the attributes that it
computes, the same must be given in `G`. -/
theorem eval_agrees {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M) :
    ∀ (p : Plan V) {H G : List V} {C D : Ctx V} {τ : V → α} {σ : Store V α},
    check S H p C = some D → (∀ v ∈ p.computes, v ∈ G ↔ v ∈ H) → M G τ → Agrees M G τ C σ →
    ∃ σ', eval I p σ = some σ' ∧ Agrees M G τ D σ'
  | .nil, H, G, C, D, τ, σ, h, _, _, hC => by
    rw [check] at h; cases h; exact ⟨σ, by rw [eval], hC⟩
  | .snoc p r bs, H, G, C, D, τ, σ, h, hH, hM, hC => by
    obtain ⟨C', hp, hr, hi, hb, rfl⟩ := check_snoc h
    rw [Plan.computes] at hH
    obtain ⟨σ', hσ', hC'⟩ := eval_agrees hS p hp
      (fun v hv => hH v (List.mem_append.2 (.inl hv))) hM hC
    have hread : σ'.read r.ins = some (r.ins.map τ) := read_eq_map fun v hv => by
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (hi v hv)
      exact (hC'.known v D hD).1
    -- the step is right for every valuation `τ'` that is like `τ` on what it depends on
    have hF : ∀ G' τ', M G' τ' →
        Like (C'.deps (r.ins ++ captured bs r.subs) ++ bs.computes) G τ G' τ' →
        Gives G' τ' r.outs (I r (evalBodies I bs r.subs σ') (r.ins.map τ)) := by
      intro G' τ' hM' hl
      have hins : r.ins.map τ = r.ins.map τ' := List.map_congr_left fun v hv => by
        obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (hi v hv)
        exact ((hC'.known v D hD).2 G' τ' hM' (hl.mono fun x hx => List.mem_append.2
          (.inl (Ctx.subset_deps (List.mem_append.2 (.inl hv)) hD hx)))).symm
      rw [hins]
      refine hS G' τ' hM' r hr _ (evalBodies_realizes hS bs hb
        (fun v hv => hH v (List.mem_append.2 (.inr (List.mem_append.2 (.inl hv))))) hC'
        (fun v hv D hD => hl.mono fun x hx => List.mem_append.2
          (.inl (Ctx.subset_deps (List.mem_append.2 (.inr hv)) hD hx)))
        (hl.mono (List.subset_append_right _ _)))
    obtain ⟨as, has, hτ⟩ := hF G τ hM fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩
    have hnew : ∀ v, v ∈ r.outs.filter (· ∉ H) ↔ v ∈ r.outs ∧ v ∉ G := fun v => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact and_congr_right fun hv => not_congr
        (hH v (List.mem_append.2 (.inr (List.mem_append.2 (.inr hv))))).symm
    refine ⟨σ'.assign r.outs as, by rw [eval]; simp [hσ', hread, has],
      hC'.assign hnew (fun v hv => hτ v ((hnew v).1 hv).1 ((hnew v).1 hv).2)
        fun v hv G' τ' hM' hl => ?_⟩
    obtain ⟨hv, hG⟩ := (hnew v).1 hv
    obtain ⟨as', has', hτ'⟩ := hF G' τ' hM' (hl.mono (List.subset_cons_self _ _))
    cases has.symm.trans has'
    have hG' : v ∉ G' := fun h => hG ((hl v List.mem_cons_self).1.1 h)
    exact Option.some.inj ((hτ' v hv hG').symm.trans (hτ v hv hG))

theorem evalBodies_realizes {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M) :
    ∀ (bs : Bodies V) {ss : List (Subtask V)} {H G G' : List V} {C : Ctx V} {τ τ' : V → α}
    {σ : Store V α}, checkBodies S H bs ss C = true → (∀ v ∈ bs.computes, v ∈ G ↔ v ∈ H) →
    Agrees M G τ C σ → (∀ v ∈ captured bs ss, ∀ D, C v = some D → Like D G τ G' τ') →
    Like bs.computes G τ G' τ' → Realizes M G' τ' ss (evalBodies I bs ss σ)
  | .nil, [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [evalBodies, Realizes]
  | .nil, _ :: _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkBodies] at h
  | .cons _ _ _, [], _, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkBodies] at h
  | .cons K p bs, s :: ss, H, G, G', C, τ, τ', σ, h, hH, hC, hcap, hl => by
    obtain ⟨hK, ⟨D, hp, ho⟩, hbs⟩ := checkBodies_cons h
    rw [Bodies.computes] at hH hl
    rw [captured] at hcap
    rw [evalBodies]
    refine ⟨fun τ'' hM'' hG' => ?_, evalBodies_realizes hS bs hbs
      (fun v hv => hH v (List.mem_append.2 (.inr hv))) hC
      (fun v hv => hcap v (List.mem_append.2 (.inr hv)))
      (hl.mono (List.subset_append_right _ _))⟩
    have henter := hC.enter (X := s.ins) (K := K) hM'' hK fun v hv hvX D hD hclean =>
      (hcap v (List.mem_append.2 (.inl (List.mem_filter.2 ⟨hv, by simpa using hvX⟩))) D hD).trans
        fun d hd => ⟨by simp [hclean d hd], fun hdG => hG' d hdG (hclean d hd)⟩
    obtain ⟨σ', hσ', hD⟩ := eval_agrees hS p hp (fun v hv => by
      have hv : v ∈ p.computes ++ bs.computes := List.mem_append.2 (.inl hv)
      rw [List.mem_append, List.mem_append, (hl v hv).1, hH v hv]) hM'' henter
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
      exact ⟨by rw [ite_eq_left hv], fun _ _ _ hl => (hl v List.mem_cons_self).2 hv⟩
    · cases hD
  unknown v hv _ := by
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
  obtain ⟨σ, hσ, hC⟩ := eval_agrees hS p hp (fun _ _ => Iff.rfl) hτ (Agrees.init G τ)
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
