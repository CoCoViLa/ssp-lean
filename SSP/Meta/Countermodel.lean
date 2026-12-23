import SSP.Meta.SearchComplete

/-!
# Certificates that no plan exists

A certificate is a finite Kripke model: a list of worlds, each a set of
attributes. It shows that a goal cannot be computed, and it can be checked
without searching.

Kripke models are defined for the whole logic in [Trufas2024, §3.4] and
[GuoChenBentzen2023, §2.3.1]. Here a world is the set of attributes that hold in
it, and worlds are ordered by inclusion.

One world is not always enough: from `(X → Y) → X` the rules do not derive `X`,
although it follows classically [MintsTyugu1982Completeness, Remark 1, p. 294].

## References

* [Trufas2024]: `papers/pdf/trufas-2024-ipl-lean.pdf`
* [GuoChenBentzen2023]: `papers/pdf/guo-chen-bentzen-2023-ipl-completeness.pdf`
* [MintsTyugu1982Completeness]: `papers/pdf/mints-tyugu-1982-completeness-ru.pdf`
-/

namespace SSP

variable {V : Type} [DecidableEq V]

/-- The world `w` respects the relations of `S`, where a subtask holds in `w` if
every larger world that contains its inputs contains its outputs. -/
def Closed (S : Spec V) (Ws : List (List V)) (w : List V) : Prop :=
  ∀ r ∈ S, r.ins ⊆ w →
    (∀ s ∈ r.subs, ∀ w' ∈ Ws, w ⊆ w' → s.ins ⊆ w' → s.outs ⊆ w') → r.outs ⊆ w

instance (S : Spec V) (Ws : List (List V)) (w : List V) : Decidable (Closed S Ws w) := by
  unfold Closed; infer_instance

/-- `Ws` shows that `g` cannot be computed from `G`. -/
def Refutes (S : Spec V) (G : List V) (g : V) (Ws : List (List V)) : Prop :=
  (∀ w ∈ Ws, Closed S Ws w) ∧ ∃ w ∈ Ws, G ⊆ w ∧ g ∉ w

instance (S : Spec V) (G : List V) (g : V) (Ws : List (List V)) :
    Decidable (Refutes S G g Ws) := by
  unfold Refutes; infer_instance

omit [DecidableEq V] in
theorem Derives.holds {S : Spec V} {Ws : List (List V)} (hW : ∀ w ∈ Ws, Closed S Ws w)
    {Γ : List V} {g : V} (h : Derives S Γ g) : ∀ w ∈ Ws, Γ ⊆ w → g ∈ w := by
  induction h with
  | given hv => exact fun _ _ hs => hs hv
  | rel hr _ _ hb ihi ihs =>
    intro w hw hs
    refine hW w hw _ hr (fun a ha => ihi a ha w hw hs) (fun s hsr w' hw' hle hin y hy => ?_) hb
    exact ihs s hsr y hy w' hw' fun x hx =>
      (List.mem_append.1 hx).elim (@hin x) (fun h => hle (hs h))

omit [DecidableEq V] in
/-- **Certificates are right**: a refuted goal is not derivable. -/
theorem Refutes.not_derives {S : Spec V} {G : List V} {g : V} {Ws : List (List V)}
    (h : Refutes S G g Ws) : ¬ Derives S G g := by
  obtain ⟨hW, w, hw, hG, hg⟩ := h
  exact fun hd => hg (hd.holds hW w hw hG)

/-- All sublists. -/
def subsets : List V → List (List V)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

omit [DecidableEq V] in
theorem filter_mem_subsets (p : V → Bool) : ∀ U : List V, U.filter p ∈ subsets U
  | [] => by simp [subsets]
  | u :: U => by
    have := filter_mem_subsets p U
    rw [subsets, List.mem_append]
    by_cases hu : p u = true
    · right; rw [List.filter_cons_of_pos hu]; exact List.mem_map.2 ⟨_, this, rfl⟩
    · left; rw [List.filter_cons_of_neg hu]; exact this

/-- What is derivable from `T` within `U`. -/
def world (S : Spec V) (U T : List V) : List V := U.filter fun v => decide (Derives S T v)

theorem mem_world {S : Spec V} {U T : List V} {v : V} :
    v ∈ world S U T ↔ v ∈ U ∧ Derives S T v := by simp [world]

/-- **Every goal that is not derivable has a certificate.** -/
theorem exists_refutes {S : Spec V} {G : List V} {g : V} (h : ¬ Derives S G g) :
    ∃ Ws, Refutes S G g Ws := by
  let U := S.atoms ++ G
  refine ⟨(subsets U).map (world S U), ?_, world S U (U.filter (· ∈ G)),
    List.mem_map.2 ⟨_, filter_mem_subsets _ U, rfl⟩, ?_, ?_⟩
  · intro w hw r hr hin hsub b hb
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hw
    refine mem_world.2 ⟨List.mem_append.2 (.inl (mem_atoms_outs hr hb)), ?_⟩
    refine .rel hr (fun a ha => (mem_world.1 (hin ha)).2) (fun s hs y hy => ?_) hb
    have hTU : ∀ t ∈ T, t ∈ U := subset_of_mem_subsets hT
    let T' := U.filter (· ∈ s.ins ++ T)
    have hT' : ∀ x, x ∈ T' ↔ x ∈ U ∧ x ∈ s.ins ++ T := fun x => by simp [T']
    have hle : T ⊆ T' := fun x hx => (hT' x).2 ⟨hTU x hx, List.mem_append.2 (.inr hx)⟩
    have hy' := hsub s hs (world S U T') (List.mem_map.2 ⟨_, filter_mem_subsets _ U, rfl⟩)
      (fun x hx => mem_world.2 ⟨(mem_world.1 hx).1, (mem_world.1 hx).2.weaken hle⟩)
      (fun x hx => by
        have hxU : x ∈ U := List.mem_append.2 (.inl (mem_atoms_ins hr hs hx))
        exact mem_world.2 ⟨hxU, .given ((hT' x).2 ⟨hxU, List.mem_append.2 (.inl hx)⟩)⟩) hy
    exact (mem_world.1 hy').2.weaken fun x hx => ((hT' x).1 hx).2
  · intro x hx
    have hxU : x ∈ U := List.mem_append.2 (.inr hx)
    exact mem_world.2 ⟨hxU, .given (by simp [hxU, hx])⟩
  · intro hg
    exact h ((mem_world.1 hg).2.weaken fun x hx => by simpa using (List.mem_filter.1 hx).2)
where
  subset_of_mem_subsets : ∀ {U T : List V}, T ∈ subsets U → ∀ t ∈ T, t ∈ U
    | [], T, h => by simp [subsets] at h; simp [h]
    | u :: U, T, h => by
      rw [subsets, List.mem_append] at h
      rcases h with h | h
      · exact fun t ht => List.mem_cons_of_mem _ (subset_of_mem_subsets h t ht)
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 h
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (subset_of_mem_subsets hT' t ht)

end SSP
