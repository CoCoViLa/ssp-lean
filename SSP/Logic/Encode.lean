import SSP.Logic.Natural
import SSP.Meta.SearchComplete

/-!
# Any propositional formula as a specification

Every question of intuitionistic propositional logic is a synthesis problem, so
the search decides this logic. This is Theorem 1 of
[MintsTyugu1982Justification, p. 228].

As there, each subformula becomes an attribute, and relations say how it depends
on its parts. Disjunction and falsity are expressed by their elimination rules,
once for each subformula `Z` [Lemma 2, p. 227]:

    A ∨ B, [A -> Z], [B -> Z] -> Z;    ⊥ -> Z;

## References

* [MintsTyugu1982Justification]: `papers/pdf/mints-tyugu-1982-justification.pdf`
-/

namespace SSP

variable {V : Type}

namespace Formula

/-- The immediate parts of a formula. -/
def parts : Formula V → List (Formula V)
  | .and A B | .or A B | .imp A B => [A, B]
  | _ => []

def subformulas : Formula V → List (Formula V)
  | .var v => [.var v]
  | .top => [.top]
  | .bot => [.bot]
  | .and A B => .and A B :: (A.subformulas ++ B.subformulas)
  | .or A B => .or A B :: (A.subformulas ++ B.subformulas)
  | .imp A B => .imp A B :: (A.subformulas ++ B.subformulas)

/-- The relations for one formula, where `U` are the attributes. -/
def rules (U : List (Formula V)) : Formula V → List (Rel (Formula V))
  | .var _ => []
  | .top => [{ ins := [], outs := [.top], method := "topI" }]
  | .bot => U.map fun Z => { ins := [.bot], outs := [Z], method := "botE" }
  | .and A B => [
      { ins := [A, B], outs := [.and A B], method := "andI" },
      { ins := [.and A B], outs := [A, B], method := "andE" }]
  | .or A B => [
      { ins := [A], outs := [.or A B], method := "orI₁" },
      { ins := [B], outs := [.or A B], method := "orI₂" }] ++
      U.map fun Z =>
        { subs := [⟨[A], [Z]⟩, ⟨[B], [Z]⟩], ins := [.or A B], outs := [Z], method := "orE" }
  | .imp A B => [
      { subs := [⟨[A], [B]⟩], ins := [], outs := [.imp A B], method := "impI" },
      { ins := [.imp A B, A], outs := [B], method := "impE" }]

/-- The relations for the formulas `U`. -/
def encode (U : List (Formula V)) : Spec (Formula V) := U.flatMap (rules U)

/-- The specification for the question whether `A` follows from `Γ`. -/
def spec (Γ : List (Formula V)) (A : Formula V) : Spec (Formula V) :=
  encode ((A :: Γ).flatMap subformulas)

theorem mem_encode {U : List (Formula V)} {A : Formula V} {r : Rel (Formula V)} (hA : A ∈ U)
    (hr : r ∈ rules U A) : r ∈ encode U := List.mem_flatMap.2 ⟨A, hA, hr⟩

end Formula

open Formula

/-! ## The relations are rules of natural deduction -/

theorem rules_sound {U : List (Formula V)} {A : Formula V} {r : Rel (Formula V)}
    (hr : r ∈ rules U A) {Γ : List (Formula V)} (hi : ∀ a ∈ r.ins, Entails Γ a)
    (hs : ∀ s ∈ r.subs, ∀ y ∈ s.outs, Entails (s.ins ++ Γ) y) : ∀ b ∈ r.outs, Entails Γ b := by
  intro b hb
  cases A with
  | var v => cases hr
  | top =>
    cases List.mem_singleton.1 hr
    cases List.mem_singleton.1 hb
    exact .topI
  | bot =>
    obtain ⟨Z, _, rfl⟩ := List.mem_map.1 hr
    exact .botE (hi _ List.mem_cons_self)
  | and A B =>
    rcases List.mem_cons.1 hr with rfl | hr
    · cases List.mem_singleton.1 hb
      exact .andI (hi _ List.mem_cons_self) (hi _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · cases List.mem_singleton.1 hr
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .andE₁ (hi _ List.mem_cons_self)
      · cases List.mem_singleton.1 hb
        exact .andE₂ (hi _ List.mem_cons_self)
  | or A B =>
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_cons.1 hr with rfl | hr
      · cases List.mem_singleton.1 hb
        exact .orI₁ (hi _ List.mem_cons_self)
      · cases List.mem_singleton.1 hr
        cases List.mem_singleton.1 hb
        exact .orI₂ (hi _ List.mem_cons_self)
    · obtain ⟨Z, _, rfl⟩ := List.mem_map.1 hr
      cases List.mem_singleton.1 hb
      exact .orE (hi _ List.mem_cons_self) (hs _ List.mem_cons_self _ List.mem_cons_self)
        (hs _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self)
  | imp A B =>
    rcases List.mem_cons.1 hr with rfl | hr
    · cases List.mem_singleton.1 hb
      exact .impI (hs _ List.mem_cons_self _ List.mem_cons_self)
    · cases List.mem_singleton.1 hr
      cases List.mem_singleton.1 hb
      exact .impE (hi _ List.mem_cons_self) (hi _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem encode_sound {U Γ : List (Formula V)} {A : Formula V} (h : Derives (encode U) Γ A) :
    Entails Γ A := by
  induction h with
  | given h => exact .hyp h
  | rel hr _ _ hb ihi ihs =>
    obtain ⟨_, _, hr⟩ := List.mem_flatMap.1 hr
    exact rules_sound hr ihi ihs _ hb

/-! ## Completeness, with prime theories as worlds -/

/-- `U` contains the parts of its formulas. -/
def PartsClosed (U : List (Formula V)) : Prop := ∀ A ∈ U, ∀ B ∈ A.parts, B ∈ U

/-- A set of formulas of `U` that is closed under the rules, consistent and prime. -/
structure Theory (U T : List (Formula V)) : Prop where
  closed : ∀ A ∈ U, Derives (encode U) T A → A ∈ T
  sub : T ⊆ U
  consistent : .bot ∉ T
  prime : ∀ A B, .or A B ∈ T → A ∈ T ∨ B ∈ T

/-- Adds formulas of `L` as long as `g` does not become derivable. -/
theorem exists_maximal {S : Spec (Formula V)} {g : Formula V} : ∀ (L T : List (Formula V)),
    ¬ Derives S T g → ∃ T', T ⊆ T' ∧ (∀ A ∈ T', A ∈ T ∨ A ∈ L) ∧ ¬ Derives S T' g ∧
      ∀ A ∈ L, A ∈ T' ∨ Derives S (A :: T') g
  | [], T, h => ⟨T, List.Subset.refl _, fun _ hA => .inl hA, h, fun _ hA => by cases hA⟩
  | B :: L, T, h => by
    by_cases hB : Derives S (B :: T) g
    · obtain ⟨T', h₁, h₂, h₃, h₄⟩ := exists_maximal L T h
      refine ⟨T', h₁, fun A hA => (h₂ A hA).imp id (List.mem_cons_of_mem _), h₃, fun A hA => ?_⟩
      rcases List.mem_cons.1 hA with rfl | hA
      · exact .inr (hB.weaken (cons_subset _ h₁))
      · exact h₄ A hA
    · obtain ⟨T', h₁, h₂, h₃, h₄⟩ := exists_maximal L (B :: T) hB
      refine ⟨T', fun x hx => h₁ (List.mem_cons_of_mem _ hx), fun A hA => ?_, h₃, fun A hA => ?_⟩
      · rcases h₂ A hA with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr List.mem_cons_self
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hA with rfl | hA
        · exact .inl (h₁ List.mem_cons_self)
        · exact h₄ A hA

/-- What is not derivable is missing in some theory. -/
theorem exists_theory {U T : List (Formula V)} (hU : PartsClosed U) (hT : T ⊆ U) {g : Formula V}
    (hg : g ∈ U) (h : ¬ Derives (encode U) T g) : ∃ T', Theory U T' ∧ T ⊆ T' ∧ g ∉ T' := by
  obtain ⟨T', h₁, h₂, h₃, h₄⟩ := exists_maximal U T h
  have hsub : T' ⊆ U := fun A hA => (h₂ A hA).elim (@hT A) id
  refine ⟨T', ⟨fun A hA hd => ?_, hsub, fun hb => ?_, fun A B hAB => ?_⟩, h₁, fun hg => h₃ (.given hg)⟩
  · refine (h₄ A hA).elim id fun hA' => (h₃ (hA'.cut fun d hd' => ?_)).elim
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hd
    · exact .given hd'
  · refine h₃ (.rel (mem_encode (hsub hb) (List.mem_map.2 ⟨g, hg, rfl⟩)) (fun a ha => ?_)
      (fun s hs => by cases hs) List.mem_cons_self)
    cases List.mem_singleton.1 ha
    exact .given hb
  · have hABU := hsub hAB
    rcases h₄ A (hU _ hABU A List.mem_cons_self) with hA | hA
    · exact .inl hA
    rcases h₄ B (hU _ hABU B (List.mem_cons_of_mem _ List.mem_cons_self)) with hB | hB
    · exact .inr hB
    refine (h₃ (.rel (mem_encode hABU (List.mem_append.2 (.inr (List.mem_map.2 ⟨g, hg, rfl⟩))))
      (fun a ha => ?_) (fun s hs y hy => ?_) List.mem_cons_self)).elim
    · cases List.mem_singleton.1 ha
      exact .given hAB
    · rcases List.mem_cons.1 hs with rfl | hs
      · cases List.mem_singleton.1 hy
        exact hA
      · cases List.mem_singleton.1 hs
        cases List.mem_singleton.1 hy
        exact hB

/-- The Kripke model of all theories. -/
def theories (U : List (Formula V)) : Kripke V where
  World := { T // Theory U T }
  le T T' := T.1 ⊆ T'.1
  refl _ := List.Subset.refl _
  trans h₁ h₂ := List.Subset.trans h₁ h₂
  val T v := .var v ∈ T.1
  mono h _ hv := h hv

/-- In a theory, exactly its members hold. -/
theorem forces_iff_mem {U : List (Formula V)} (hU : PartsClosed U) {A : Formula V} (hA : A ∈ U) :
    ∀ T : (theories U).World, (theories U).Forces T A ↔ A ∈ T.1 := by
  have left : ∀ {B C D : Formula V}, B.parts = [C, D] → B ∈ U → C ∈ U := fun h hB =>
    hU _ hB _ (h ▸ List.mem_cons_self)
  have right : ∀ {B C D : Formula V}, B.parts = [C, D] → B ∈ U → D ∈ U := fun h hB =>
    hU _ hB _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  induction A with
  | var v => exact fun T => Iff.rfl
  | top =>
    refine fun T => ⟨fun _ => T.2.closed _ hA ?_, fun _ => trivial⟩
    exact .rel (mem_encode hA List.mem_cons_self) (fun a ha => by cases ha)
      (fun s hs => by cases hs) List.mem_cons_self
  | bot => exact fun T => ⟨False.elim, T.2.consistent⟩
  | and B C ihB ihC =>
    have hB := left rfl hA
    have hC := right rfl hA
    intro T
    constructor
    · intro h
      refine T.2.closed _ hA (.rel (mem_encode hA List.mem_cons_self) (fun a ha => ?_)
        (fun s hs => by cases hs) List.mem_cons_self)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact .given ((ihB hB T).1 h.1)
      · cases List.mem_singleton.1 ha
        exact .given ((ihC hC T).1 h.2)
    · intro h
      have hd : ∀ D ∈ [B, C], Derives (encode U) T.1 D := fun D hD =>
        .rel (mem_encode hA (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun a ha => by cases List.mem_singleton.1 ha; exact .given h)
          (fun s hs => by cases hs) hD
      exact ⟨(ihB hB T).2 (T.2.closed _ hB (hd B List.mem_cons_self)),
        (ihC hC T).2 (T.2.closed _ hC (hd C (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | or B C ihB ihC =>
    have hB := left rfl hA
    have hC := right rfl hA
    intro T
    constructor
    · intro h
      rcases h with h | h
      · refine T.2.closed _ hA (.rel (mem_encode hA (List.mem_append.2 (.inl List.mem_cons_self)))
          (fun a ha => ?_) (fun s hs => by cases hs) List.mem_cons_self)
        cases List.mem_singleton.1 ha
        exact .given ((ihB hB T).1 h)
      · refine T.2.closed _ hA (.rel (mem_encode hA (List.mem_append.2 (.inl
          (List.mem_cons_of_mem _ List.mem_cons_self))))
          (fun a ha => ?_) (fun s hs => by cases hs) List.mem_cons_self)
        cases List.mem_singleton.1 ha
        exact .given ((ihC hC T).1 h)
    · exact fun h => (T.2.prime B C h).imp (ihB hB T).2 (ihC hC T).2
  | imp B C ihB ihC =>
    have hB := left rfl hA
    have hC := right rfl hA
    intro T
    constructor
    · intro h
      refine T.2.closed _ hA (.rel (mem_encode hA List.mem_cons_self) (fun a ha => by cases ha)
        (fun s hs y hy => ?_) List.mem_cons_self)
      cases List.mem_singleton.1 hs
      cases List.mem_singleton.1 hy
      apply Classical.byContradiction
      intro hn
      obtain ⟨T', hT', hsub, hCT⟩ := exists_theory hU (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hB
        · exact T.2.sub hx) hC hn
      exact hCT ((ihC hC ⟨T', hT'⟩).1 (h ⟨T', hT'⟩ (fun x hx => hsub (List.mem_cons_of_mem _ hx))
        ((ihB hB ⟨T', hT'⟩).2 (hsub List.mem_cons_self))))
    · intro h T' hle hBT
      refine (ihC hC T').2 (T'.2.closed _ hC (.rel (mem_encode hA
        (List.mem_cons_of_mem _ List.mem_cons_self)) (fun a ha => ?_)
        (fun s hs => by cases hs) List.mem_cons_self))
      rcases List.mem_cons.1 ha with rfl | ha
      · exact .given (hle h)
      · cases List.mem_singleton.1 ha
        exact .given ((ihB hB T').1 hBT)

theorem encode_complete {U Γ : List (Formula V)} (hU : PartsClosed U) (hΓ : Γ ⊆ U)
    {A : Formula V} (hA : A ∈ U) (h : Entails Γ A) : Derives (encode U) Γ A := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨T, hT, hsub, hAT⟩ := exists_theory hU hΓ hA hn
  exact hAT ((forces_iff_mem hU hA ⟨T, hT⟩).1 (h.sound (theories U) ⟨T, hT⟩ fun B hB =>
    (forces_iff_mem hU (hΓ hB) ⟨T, hT⟩).2 (hsub hB)))

theorem self_mem_subformulas (A : Formula V) : A ∈ A.subformulas := by
  cases A <;> exact List.mem_cons_self

theorem subformulas_partsClosed (A : Formula V) : PartsClosed A.subformulas := by
  intro B hB C hC
  induction A with
  | var _ | top | bot =>
    cases List.mem_singleton.1 hB
    cases hC
  | and A A' ih ih' | or A A' ih ih' | imp A A' ih ih' =>
    refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
    rcases List.mem_cons.1 hB with rfl | hB
    · rcases List.mem_cons.1 hC with rfl | hC
      · exact .inl (self_mem_subformulas _)
      · cases List.mem_singleton.1 hC
        exact .inr (self_mem_subformulas _)
    · exact (List.mem_append.1 hB).imp ih ih'

/-- **Intuitionistic propositional logic is structural synthesis**: `A` follows
from `Γ` exactly if it is derivable in the specification for this question. -/
theorem entails_iff_derives {Γ : List (Formula V)} {A : Formula V} :
    Entails Γ A ↔ Derives (spec Γ A) Γ A := by
  refine ⟨encode_complete ?_ ?_ ?_, encode_sound⟩
  · intro B hB C hC
    obtain ⟨D, hD, hB⟩ := List.mem_flatMap.1 hB
    exact List.mem_flatMap.2 ⟨D, hD, subformulas_partsClosed D B hB C hC⟩
  · exact fun B hB => List.mem_flatMap.2 ⟨B, List.mem_cons_of_mem _ hB, self_mem_subformulas B⟩
  · exact List.mem_flatMap.2 ⟨A, List.mem_cons_self, self_mem_subformulas A⟩

/-- The search decides intuitionistic propositional logic. -/
instance [DecidableEq V] (Γ : List (Formula V)) (A : Formula V) : Decidable (Entails Γ A) :=
  decidable_of_iff _ entails_iff_derives.symm

end SSP
