import SSP.Core.Eval
import SSP.Meta.CheckerSound

/-!
# Accepted plans run to the end

If every method returns a result whenever the functions it is given do, an
accepted plan never fails and never reads an attribute that has no value.
-/

namespace SSP

variable {V α : Type} [DecidableEq V]

theorem lookup_zip_isSome {X : List V} {as : List α} {v : V}
    (hlen : as.length = X.length) (hv : v ∈ X) : ((X.zip as).lookup v).isSome = true := by
  induction X generalizing as with
  | nil => simp at hv
  | cons x X ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      rw [List.zip_cons_cons, List.lookup_cons]
      by_cases hx : v = x
      · subst hx; simp
      · have : (v == x) = false := by simpa using hx
        rw [this]
        exact ih (by simpa using hlen) ((List.mem_cons.1 hv).resolve_left hx)

/-- The function returns the right number of values for the right number of
arguments. -/
def Fn.Total (f : Fn α) (s : Subtask V) : Prop :=
  ∀ as : List α, as.length = s.ins.length → ∃ bs, f as = some bs ∧ bs.length = s.outs.length

/-- One total function for each subtask. -/
def AllTotal : List (Subtask V) → List (Fn α) → Prop
  | [], [] => True
  | s :: ss, f :: fs => f.Total s ∧ AllTotal ss fs
  | _, _ => False

/-- The methods of `S` return a result when the functions they are given are total. -/
def Interp.Total (I : Interp V α) (S : Spec V) : Prop :=
  ∀ r ∈ S, ∀ (fs : List (Fn α)) (as : List α), AllTotal r.subs fs →
    as.length = r.ins.length → ∃ bs, I r fs as = some bs ∧ bs.length = r.outs.length

/-- Every attribute the checker knows has a value. -/
def Covers (C : Ctx V) (σ : Store V α) : Prop := ∀ v, C.knows v = true → (σ v).isSome = true

omit [DecidableEq V] in
theorem read_total {σ : Store V α} : ∀ {vs : List V}, (∀ v ∈ vs, (σ v).isSome = true) →
    ∃ as, σ.read vs = some as ∧ as.length = vs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | v :: vs, h => by
    obtain ⟨as, has, hl⟩ := read_total (σ := σ) (vs := vs) fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h v List.mem_cons_self)
    exact ⟨a :: as, by simp [Store.read, ha, has], by simp [hl]⟩

theorem Covers.assign {C : Ctx V} {σ : Store V α} (h : Covers C σ) {outs new T : List V}
    {as : List α} (hl : as.length = outs.length) (hn : new ⊆ outs) :
    Covers (C.extend new T) (σ.assign outs as) := by
  intro v hv
  unfold Store.assign
  cases hσ : σ v with
  | some a => rfl
  | none =>
    rcases Ctx.knows_extend.1 hv with hv | hv
    · have := h v hv; simp [hσ] at this
    · exact lookup_zip_isSome hl (hn hv)

theorem Covers.enter {C : Ctx V} {σ : Store V α} (h : Covers C σ) {X K : List V}
    {as : List α} (hl : as.length = X.length) : Covers (C.enter X K) (σ.enter X K as) := by
  intro v hv
  unfold Ctx.knows Ctx.enter at hv
  unfold Store.enter
  split
  · exact lookup_zip_isSome hl ‹_›
  · split
    · simp_all [Covers, Ctx.knows]
    · simp_all

mutual
theorem eval_total {S : Spec V} {I : Interp V α} (hI : I.Total S) : ∀ (p : Plan V) {G : List V}
    {C D : Ctx V} {σ : Store V α}, check S G p C = some D → Covers C σ →
    ∃ σ', eval I p σ = some σ' ∧ Covers D σ'
  | .nil, _, C, D, σ, h, hC => by
    rw [check] at h; cases h; exact ⟨σ, by rw [eval], hC⟩
  | .snoc p r bs, _, C, D, σ, h, hC => by
    obtain ⟨C', hp, hr, hi, hb, rfl⟩ := check_snoc h
    obtain ⟨σ', hσ', hC'⟩ := eval_total hI p hp hC
    obtain ⟨as, has, hasl⟩ := read_total (σ := σ') fun a ha => hC' a (hi a ha)
    obtain ⟨res, hres, hresl⟩ := hI r hr _ as (evalBodies_total hI bs hb hC') hasl
    exact ⟨σ'.assign r.outs res, by rw [eval]; simp [hσ', has, hres], 
      hC'.assign hresl fun _ hv => (List.mem_filter.1 hv).1⟩

theorem evalBodies_total {S : Spec V} {I : Interp V α} (hI : I.Total S) : ∀ (bs : Bodies V)
    {ss : List (Subtask V)} {G : List V} {C : Ctx V} {σ : Store V α},
    checkBodies S G bs ss C = true → Covers C σ → AllTotal ss (evalBodies I bs ss σ)
  | .nil, [], _, _, _, _, _ => by simp [evalBodies, AllTotal]
  | .nil, _ :: _, _, _, _, h, _ => by simp [checkBodies] at h
  | .cons _ _ _, [], _, _, _, h, _ => by simp [checkBodies] at h
  | .cons K p bs, s :: ss, _, C, σ, h, hC => by
    obtain ⟨_, ⟨D, hp, ho⟩, hbs⟩ := checkBodies_cons h
    rw [evalBodies]
    refine ⟨fun as hl => ?_, evalBodies_total hI bs hbs hC⟩
    obtain ⟨σ', hσ', hD⟩ := eval_total hI p hp (hC.enter (as := as) hl)
    obtain ⟨res, hres, hresl⟩ := read_total (σ := σ') fun y hy => hD y (ho y hy)
    exact ⟨res, by simp [hσ', hres], hresl⟩
end

/-- **Accepted plans run to the end**, and all goals get a value. -/
theorem accepts_runs {S : Spec V} {G goals : List V} {p : Plan V} {I : Interp V α}
    (h : accepts S G goals p = true) (hI : I.Total S) (τ : V → α) :
    ∃ σ, eval I p (Store.init G τ) = some σ ∧ ∀ g ∈ goals, (σ g).isSome = true := by
  obtain ⟨C, hp, hg⟩ := accepts_iff.1 h
  obtain ⟨σ, hσ, hC⟩ := eval_total hI p (σ := Store.init G τ) hp (fun v hv => by
    simp [Store.init, Ctx.knows_init.1 hv])
  exact ⟨σ, hσ, fun g hgg => hC g (hg g hgg)⟩

end SSP
