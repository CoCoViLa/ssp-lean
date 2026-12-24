import SSP.Contexts
import SSP.Meta.Progress
import SSP.Meta.Meaning
import SSP.Meta.SearchComplete

/-!
# Programs with independent subtasks

The theorems about plans carry over to programs. A solved independent subtask is a
fixed function, so once the subtasks of a relation are solved it is an ordinary
relation, and a method that is given their functions is an ordinary method.

## References

* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSP

variable {V α : Type} [DecidableEq V]

theorem mem_usable {L : System V} {T : List (IndepSubtask V)} {C : String} {r : Rel V} :
    r ∈ L.usable T C ↔ r ∈ L.spec C ∧ r.indep ⊆ T := by
  simp [System.usable]

theorem ok_cons {L : System V} {P : Program V} {c : IndepSubtask V} {p : Plan V} :
    Program.ok L ((c, p) :: P) = true ↔
      accepts (L.usable P.solved c.ctx) c.ins c.outs p = true ∧ P.ok L = true := by
  simp [Program.ok]

omit [DecidableEq V] in
theorem mem_solved_cons {P : Program V} {c d : IndepSubtask V} {p : Plan V} :
    c ∈ Program.solved ((d, p) :: P) ↔ c = d ∨ c ∈ P.solved := by
  simp [Program.solved]

/-! ## Derivability -/

omit [DecidableEq V] in
/-- Without independent subtasks this is derivability as before. In general more is
asked: leaving out the subtasks only makes a problem easier. -/
theorem DerivesIn.derives {L : System V} {C : String} {Γ : List V} {v : V}
    (h : DerivesIn L C Γ v) : Derives (L.spec C) Γ v := by
  induction h with
  | given hv => exact .given hv
  | rel hr _ _ _ hb ihi ihs _ => exact .rel hr ihi ihs hb

/-- What is derivable once some solvable subtasks are solved, is derivable. -/
theorem Derives.derivesIn {L : System V} {T : List (IndepSubtask V)}
    (hT : ∀ c ∈ T, L.Solvable c) {C : String} {Γ : List V} {v : V}
    (h : Derives (L.usable T C) Γ v) : DerivesIn L C Γ v := by
  induction h with
  | given hv => exact .given hv
  | rel hr _ _ hb ihi ihs =>
    obtain ⟨hr, hc⟩ := mem_usable.1 hr
    exact .rel hr ihi ihs (fun c hcr => hT c (hc hcr)) hb

/-- **Soundness.** An accepted program solves only what is solvable. -/
theorem ok_sound {L : System V} : ∀ {P : Program V}, P.ok L = true → ∀ c ∈ P.solved, L.Solvable c
  | [], _ => by simp [Program.solved]
  | (_, _) :: _, h => by
    obtain ⟨hp, hP⟩ := ok_cons.1 h
    intro c hc
    rcases mem_solved_cons.1 hc with rfl | hc
    · exact fun y hy => (accepts_sound hp y hy).derivesIn (ok_sound hP)
    · exact ok_sound hP c hc

/-! ## Running -/

theorem init_eq_enter (G : List V) : Ctx.init G = Ctx.enter (fun _ => none) G [] := by
  funext v; simp [Ctx.init, Ctx.enter]

theorem Store.init_eq_enter (G : List V) (τ : V → α) :
    Store.init G τ = Store.enter (fun _ => none) G [] (G.map τ) := by
  funext v
  by_cases hv : v ∈ G
  · simp [Store.init, Store.enter, hv, lookup_zip_map hv]
  · simp [Store.init, Store.enter, hv]

/-- One total function for each independent subtask. -/
def AllTotalIn (cs : List (IndepSubtask V)) (fs : List (Fn α)) : Prop :=
  AllTotal (cs.map (·.toSubtask)) fs

/-- The methods return a result when the functions they are given are total. -/
def Methods.Total (I : Methods V α) (L : System V) : Prop :=
  ∀ C, ∀ r ∈ L.spec C, ∀ (hs fs : List (Fn α)) (as : List α), AllTotalIn r.indep hs →
    AllTotal r.subs fs → as.length = r.ins.length →
    ∃ bs, I C r hs fs as = some bs ∧ bs.length = r.outs.length

omit [DecidableEq V] in
theorem allTotalIn_map {f : IndepSubtask V → Fn α} : ∀ {cs : List (IndepSubtask V)},
    (∀ c ∈ cs, (f c).Total c.toSubtask) → AllTotalIn cs (cs.map f)
  | [], _ => trivial
  | c :: _, h => ⟨h c List.mem_cons_self,
      allTotalIn_map fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

/-- A plan that starts from its inputs alone is a total function. -/
theorem Plan.fn_total {S : Spec V} {I : Interp V α} (hI : I.Total S) {s : Subtask V} {p : Plan V}
    (h : accepts S s.ins s.outs p = true) : (p.fn I s).Total s := by
  intro as hl
  obtain ⟨C, hp, hg⟩ := accepts_iff.1 h
  rw [init_eq_enter] at hp
  have h0 : Covers (V := V) (α := α) (fun _ => none) (fun _ => none) := by
    intro v hv; simp [Ctx.knows] at hv
  obtain ⟨σ, hσ, hC⟩ := eval_total hI p hp (h0.enter hl)
  obtain ⟨bs, hbs, hbl⟩ := read_total fun y hy => hC y (hg y hy)
  exact ⟨bs, by simp [Plan.fn, hσ, hbs], hbl⟩

/-- **Accepted programs run to the end.** -/
theorem ok_runs {L : System V} {I : Methods V α} (hI : I.Total L) : ∀ {P : Program V},
    P.ok L = true → ∀ c ∈ P.solved, (P.fn I c).Total c.toSubtask
  | [], _ => by simp [Program.solved]
  | (d, p) :: P, h => by
    obtain ⟨hp, hP⟩ := ok_cons.1 h
    have ih := ok_runs hI hP
    intro c hc
    rw [Program.fn]
    split
    · rename_i hcd
      subst hcd
      refine Plan.fn_total (fun r hr fs as hfs has => ?_) hp
      obtain ⟨hr, hcr⟩ := mem_usable.1 hr
      exact hI _ r hr _ fs as (allTotalIn_map fun e he => ih e (hcr he)) hfs has
    · rename_i hcd
      exact ih c ((mem_solved_cons.1 hc).resolve_left hcd)

/-! ## Meaning -/

/-- `f` computes the right outputs of `s` for all inputs that `M` allows. -/
def Right (M : Family V α) (s : Subtask V) (f : Fn α) : Prop :=
  ∀ τ, M s.ins τ → f (s.ins.map τ) = some (s.outs.map τ)

/-- One right function for each independent subtask, in the family of its context. -/
def AllRight (M : String → Family V α) : List (IndepSubtask V) → List (Fn α) → Prop
  | [], [] => True
  | c :: cs, f :: fs => Right (M c.ctx) c.toSubtask f ∧ AllRight M cs fs
  | _, _ => False

/-- `IsModel` for all contexts at once. A function for an independent subtask has to
be right for all valuations of its context, whatever the values outside are. -/
def IsModelIn (I : Methods V α) (L : System V) (M : String → Family V α) : Prop :=
  ∀ C G τ, M C G τ → ∀ r ∈ L.spec C, ∀ hs, AllRight M r.indep hs →
    ∀ fs, Realizes (M C) G τ r.subs fs → I C r hs fs (r.ins.map τ) = some (r.outs.map τ)

omit [DecidableEq V] in
theorem allRight_map {M : String → Family V α} {f : IndepSubtask V → Fn α} :
    ∀ {cs : List (IndepSubtask V)}, (∀ c ∈ cs, Right (M c.ctx) c.toSubtask (f c)) →
    AllRight M cs (cs.map f)
  | [], _ => trivial
  | c :: _, h => ⟨h c List.mem_cons_self,
      allRight_map fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

theorem Plan.fn_right {S : Spec V} {I : Interp V α} {M : Family V α} (hS : IsModel I S M)
    {s : Subtask V} {p : Plan V} (h : accepts S s.ins s.outs p = true) : Right M s (p.fn I s) := by
  intro τ hτ
  obtain ⟨σ, hσ, hg⟩ := accepts_correct hS h hτ
  rw [Store.init_eq_enter] at hσ
  simp [Plan.fn, hσ, read_eq_map hg]

/-- **Accepted programs are correct**: for each subtask they solve, they compute the
values that its context demands. -/
theorem ok_correct {L : System V} {I : Methods V α} {M : String → Family V α}
    (hM : IsModelIn I L M) : ∀ {P : Program V}, P.ok L = true →
    ∀ c ∈ P.solved, Right (M c.ctx) c.toSubtask (P.fn I c)
  | [], _ => by simp [Program.solved]
  | (d, p) :: P, h => by
    obtain ⟨hp, hP⟩ := ok_cons.1 h
    have ih := ok_correct hM hP
    intro c hc
    rw [Program.fn]
    split
    · rename_i hcd
      subst hcd
      refine Plan.fn_right (fun G τ hτ r hr fs hfs => ?_) hp
      obtain ⟨hr, hcr⟩ := mem_usable.1 hr
      exact hM _ G τ hτ r hr _ (allRight_map fun e he => ih e (hcr he)) fs hfs
    · rename_i hcd
      exact ih c ((mem_solved_cons.1 hc).resolve_left hcd)

/-- **Any two accepted programs agree** on what they both solve. -/
theorem ok_agree {L : System V} {I : Methods V α} {M : String → Family V α}
    (hM : IsModelIn I L M) {P Q : Program V} (hP : P.ok L = true) (hQ : Q.ok L = true)
    {c : IndepSubtask V} (hcP : c ∈ P.solved) (hcQ : c ∈ Q.solved) {τ : V → α}
    (hτ : M c.ctx c.ins τ) : P.fn I c (c.ins.map τ) = Q.fn I c (c.ins.map τ) :=
  (ok_correct hM hP c hcP τ hτ).trans (ok_correct hM hQ c hcQ τ hτ).symm

/-! ## Search -/

theorem next_some_spec {L : System V} {P : Program V} {c : IndepSubtask V} {p : Plan V} :
    ∀ {cs : List (IndepSubtask V)}, L.next P cs = some (c, p) →
    c ∈ cs ∧ c ∉ P.solved ∧ L.trySolve P c = some p
  | [], h => by simp [System.next] at h
  | d :: cs, h => by
    rw [System.next] at h
    split at h
    · obtain ⟨h1, h2⟩ := next_some_spec h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rename_i hd
      split at h
      · rename_i q hq
        cases h
        exact ⟨List.mem_cons_self, hd, hq⟩
      · obtain ⟨h1, h2⟩ := next_some_spec h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem next_none_spec {L : System V} {P : Program V} :
    ∀ {cs : List (IndepSubtask V)}, L.next P cs = none →
    ∀ c ∈ cs, c ∈ P.solved ∨ L.trySolve P c = none
  | [], _ => by simp
  | d :: cs, h => by
    rw [System.next] at h
    intro c hc
    split at h
    · rename_i hd
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl hd
      · exact next_none_spec h c hc
    · split at h
      · cases h
      · rename_i hq
        rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr hq
        · exact next_none_spec h c hc

theorem loop_ok {L : System V} : ∀ (n : Nat) {P : Program V}, P.ok L = true →
    (L.loop n P).ok L = true
  | 0, _, h => h
  | n + 1, P, h => by
    rw [System.loop]
    split
    · exact h
    · rename_i e he
      obtain ⟨_, _, hp⟩ := next_some_spec he
      exact loop_ok n (ok_cons.2 ⟨solve_accepts hp, h⟩)

theorem loop_nodup {L : System V} : ∀ (n : Nat) {P : Program V}, P.solved.Nodup →
    (L.loop n P).solved.Nodup
  | 0, _, h => h
  | n + 1, P, h => by
    rw [System.loop]
    split
    · exact h
    · rename_i e he
      obtain ⟨_, hn, _⟩ := next_some_spec he
      exact loop_nodup n (List.nodup_cons.2 ⟨hn, h⟩)

theorem loop_next {L : System V} : ∀ (n : Nat) {P : Program V},
    missing L.indep P.solved ≤ n → L.next (L.loop n P) L.indep = none
  | 0, P, h => by
    rw [System.loop]
    cases he : L.next P L.indep with
    | none => rfl
    | some e =>
      obtain ⟨hc, hn, _⟩ := next_some_spec he
      have := missing_lt (Γ := P.solved) (Δ := e.1 :: P.solved)
        (fun _ h => List.mem_cons_of_mem _ h) hc List.mem_cons_self hn
      omega
  | n + 1, P, h => by
    rw [System.loop]
    split
    · assumption
    · rename_i e he
      obtain ⟨hc, hn, _⟩ := next_some_spec he
      have := missing_lt (Γ := P.solved) (Δ := e.1 :: P.solved)
        (fun _ h => List.mem_cons_of_mem _ h) hc List.mem_cons_self hn
      exact loop_next n (P := e :: P) (by
        show missing L.indep (e.1 :: P.solved) ≤ n
        omega)

omit [DecidableEq V] in
theorem mem_indep {L : System V} {C : String} {r : Rel V} (hr : r ∈ L.spec C)
    {c : IndepSubtask V} (hc : c ∈ r.indep) : c ∈ L.indep := by
  unfold System.spec at hr
  cases hS : L.lookup C with
  | none => simp [hS] at hr
  | some S =>
    rw [hS] at hr
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 hS
    exact List.mem_flatMap.2 ⟨(C, S), by simp, List.mem_flatMap.2 ⟨r, hr, hc⟩⟩

theorem solveAll_ok (L : System V) : L.solveAll.ok L = true := loop_ok _ rfl

theorem solveAll_nodup (L : System V) : L.solveAll.solved.Nodup := loop_nodup _ List.nodup_nil

/-- With the subtasks that the search has solved, everything derivable is derivable
without looking at subtasks again. -/
theorem DerivesIn.usable {L : System V} {C : String} {Γ : List V} {v : V}
    (h : DerivesIn L C Γ v) : Derives (L.usable L.solveAll.solved C) Γ v := by
  induction h with
  | given hv => exact .given hv
  | rel hr _ _ _ hb ihi ihs ihc =>
    refine .rel (mem_usable.2 ⟨hr, fun c hc => ?_⟩) ihi ihs hb
    refine (next_none_spec (loop_next _ (missing_le_length _ _)) c (mem_indep hr hc)).resolve_right
      fun hn => ?_
    obtain ⟨p, hp⟩ := solve_complete (ihc c hc)
    simp [System.trySolve, System.solveAll] at hn hp
    simp [hn] at hp

/-- The search solves exactly the solvable subtasks. -/
theorem mem_solveAll {L : System V} {C : String} {Γ : List V} {v : V} :
    Derives (L.usable L.solveAll.solved C) Γ v ↔ DerivesIn L C Γ v :=
  ⟨Derives.derivesIn (ok_sound (solveAll_ok L)), DerivesIn.usable⟩

instance (L : System V) (C : String) (Γ : List V) (v : V) : Decidable (DerivesIn L C Γ v) :=
  decidable_of_iff _ mem_solveAll

/-- **The checker accepts every program that the search returns.** -/
theorem System.solve_ok {L : System V} {c : IndepSubtask V} {P : Program V}
    (h : L.solve c = some P) : P.ok L = true ∧ c ∈ P.solved := by
  unfold System.solve at h
  split at h
  · cases h
    exact ⟨solveAll_ok L, ‹_›⟩
  · split at h
    · cases h
    · rename_i p hp
      cases h
      exact ⟨ok_cons.2 ⟨solve_accepts hp, solveAll_ok L⟩, mem_solved_cons.2 (.inl rfl)⟩

/-- **The search plans each subtask once.** -/
theorem System.solve_nodup {L : System V} {c : IndepSubtask V} {P : Program V}
    (h : L.solve c = some P) : P.solved.Nodup := by
  unfold System.solve at h
  split at h
  · cases h
    exact solveAll_nodup L
  · split at h
    · cases h
    · cases h
      exact List.nodup_cons.2 ⟨‹_›, solveAll_nodup L⟩

/-- **The search finds a program whenever the problem is solvable.** -/
theorem System.solve_complete {L : System V} {c : IndepSubtask V} (h : L.Solvable c) :
    ∃ P, L.solve c = some P := by
  obtain ⟨p, hp⟩ := SSP.solve_complete fun y hy => (h y hy).usable
  unfold System.solve System.trySolve
  rw [hp]
  split <;> exact ⟨_, rfl⟩

/-- **A problem is solvable exactly if there is an accepted program for it.** -/
theorem solvable_iff_ok {L : System V} {c : IndepSubtask V} :
    L.Solvable c ↔ ∃ P : Program V, P.ok L = true ∧ c ∈ P.solved := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := System.solve_complete h
    exact ⟨P, System.solve_ok hP⟩
  · rintro ⟨P, hP, hc⟩
    exact ok_sound hP c hc

end SSP
