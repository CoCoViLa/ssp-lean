import SSP.Core.Syntax

/-!
# Derivability

`Derives S Γ v` says that `v` is computable from the attributes `Γ` with the
relations of `S`. It is the logical reading of a specification: a relation
`[x -> y], a -> b` is the implication `(x → y) → a → b`.
-/

namespace SSP

variable {V : Type}

inductive Derives (S : Spec V) : List V → V → Prop
  | given {Γ : List V} {v : V} : v ∈ Γ → Derives S Γ v
  | rel {Γ : List V} {r : Rel V} {b : V} :
      r ∈ S →
      (∀ a ∈ r.ins, Derives S Γ a) →
      (∀ s ∈ r.subs, ∀ y ∈ s.outs, Derives S (s.ins ++ Γ) y) →
      b ∈ r.outs →
      Derives S Γ b

/-- What is computable stays computable when more is given. -/
theorem Derives.weaken {S : Spec V} {Γ Δ : List V} {v : V}
    (h : Derives S Γ v) (hsub : Γ ⊆ Δ) : Derives S Δ v := by
  induction h generalizing Δ with
  | given hv => exact .given (hsub hv)
  | rel hr _ _ hb ihi ihs =>
    refine .rel hr (fun a ha => ihi a ha hsub) (fun s hs y hy => ihs s hs y hy ?_) hb
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_append.2 (.inl h)
    · exact List.mem_append.2 (.inr (hsub h))

/-- Computed attributes can be used like given ones. -/
theorem Derives.cut {S : Spec V} {Γ Δ : List V} {v : V}
    (h : Derives S Δ v) (hΔ : ∀ d ∈ Δ, Derives S Γ d) : Derives S Γ v := by
  induction h generalizing Γ with
  | given hv => exact hΔ _ hv
  | rel hr _ _ hb ihi ihs =>
    refine .rel hr (fun a ha => ihi a ha hΔ) (fun s hs y hy => ihs s hs y hy ?_) hb
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact .given (List.mem_append.2 (.inl h))
    · exact (hΔ d h).weaken (fun _ hx => List.mem_append.2 (.inr hx))

end SSP
