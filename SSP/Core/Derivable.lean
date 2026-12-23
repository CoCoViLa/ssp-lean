import SSP.Core.Syntax

/-!
# Derivability

`Derives S Γ v` says that `v` is computable from the attributes `Γ` with the
relations of `S`. It is the logical reading of a specification: a relation
`[x -> y], a -> b` is the implication `(x → y) → a → b`.

These are the structural synthesis rules without their program terms. That they
derive exactly what intuitionistic logic derives is Theorem 2 of
[MintsTyugu1982Justification, p. 228], Theorem 1 of
[MintsTyugu1982Completeness, p. 293] and Theorem 3.2 of
[MatskinTyugu2001, p. 8]. It is not formalized here.

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
* [MintsTyugu1982Completeness]: `papers/pdf/mints-tyugu-1982-completeness-ru.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
-/

namespace SSP

variable {V : Type}

/-- `given` is the logical axiom. `rel` is the rule (→ − −) of
[MintsTyugu1982Justification, §3.3, p. 223] and [MatskinTyugu2001, Def. 3.1,
p. 7], or (→ −) if the relation has no subtasks. The premise for a subtask is
its solvability in the state `Γ` [Grigorenko2010, Def. 4.9]. -/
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
