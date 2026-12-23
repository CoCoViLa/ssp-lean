/-!
# Intuitionistic propositional logic

Formulas, natural deduction and Kripke models, independent of specifications.

## References

* [Trufas2024]: `papers/pdf/trufas-2024-ipl-lean.pdf`
-/

namespace SSP

/-- Propositional formulas over the variables `V`. -/
inductive Formula (V : Type) where
  | var (v : V)
  | top
  | bot
  | and (A B : Formula V)
  | or (A B : Formula V)
  | imp (A B : Formula V)
  deriving DecidableEq, Repr

variable {V : Type}

/-- Natural deduction: `A` follows from the assumptions `Γ`. -/
inductive Entails : List (Formula V) → Formula V → Prop
  | hyp {Γ : List (Formula V)} {A : Formula V} : A ∈ Γ → Entails Γ A
  | topI {Γ : List (Formula V)} : Entails Γ .top
  | botE {Γ : List (Formula V)} {A : Formula V} : Entails Γ .bot → Entails Γ A
  | andI {Γ : List (Formula V)} {A B : Formula V} :
      Entails Γ A → Entails Γ B → Entails Γ (.and A B)
  | andE₁ {Γ : List (Formula V)} {A B : Formula V} : Entails Γ (.and A B) → Entails Γ A
  | andE₂ {Γ : List (Formula V)} {A B : Formula V} : Entails Γ (.and A B) → Entails Γ B
  | orI₁ {Γ : List (Formula V)} {A B : Formula V} : Entails Γ A → Entails Γ (.or A B)
  | orI₂ {Γ : List (Formula V)} {A B : Formula V} : Entails Γ B → Entails Γ (.or A B)
  | orE {Γ : List (Formula V)} {A B C : Formula V} :
      Entails Γ (.or A B) → Entails (A :: Γ) C → Entails (B :: Γ) C → Entails Γ C
  | impI {Γ : List (Formula V)} {A B : Formula V} : Entails (A :: Γ) B → Entails Γ (.imp A B)
  | impE {Γ : List (Formula V)} {A B : Formula V} :
      Entails Γ (.imp A B) → Entails Γ A → Entails Γ B

theorem cons_subset {α : Type} {Γ Δ : List α} (A : α) (h : Γ ⊆ Δ) : A :: Γ ⊆ A :: Δ := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h hx)

theorem Entails.weaken {Γ Δ : List (Formula V)} {A : Formula V} (h : Entails Γ A)
    (hs : Γ ⊆ Δ) : Entails Δ A := by
  induction h generalizing Δ with
  | hyp h => exact .hyp (hs h)
  | topI => exact .topI
  | botE _ ih => exact .botE (ih hs)
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ hs) (ih₂ hs)
  | andE₁ _ ih => exact .andE₁ (ih hs)
  | andE₂ _ ih => exact .andE₂ (ih hs)
  | orI₁ _ ih => exact .orI₁ (ih hs)
  | orI₂ _ ih => exact .orI₂ (ih hs)
  | orE _ _ _ ih ih₁ ih₂ => exact .orE (ih hs) (ih₁ (cons_subset _ hs)) (ih₂ (cons_subset _ hs))
  | impI _ ih => exact .impI (ih (cons_subset _ hs))
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ hs) (ih₂ hs)

/-! ## Conjunctions of lists -/

/-- The conjunction of a list of formulas. -/
def Formula.all : List (Formula V) → Formula V
  | [] => .top
  | A :: L => .and A (all L)

/-- The conjunction of a list of variables. -/
def Formula.vars (vs : List V) : Formula V := .all (vs.map .var)

theorem entails_all {Γ : List (Formula V)} {L : List (Formula V)} :
    Entails Γ (.all L) ↔ ∀ A ∈ L, Entails Γ A := by
  induction L with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => .topI⟩
  | cons A L ih =>
    constructor
    · intro h B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact .andE₁ h
      · exact ih.1 (.andE₂ h) B hB
    · intro h
      exact .andI (h A List.mem_cons_self) (ih.2 fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem entails_vars {Γ : List (Formula V)} {vs : List V} :
    Entails Γ (.vars vs) ↔ ∀ v ∈ vs, Entails Γ (.var v) := by
  unfold Formula.vars
  rw [entails_all]
  constructor
  · exact fun h v hv => h _ (List.mem_map.2 ⟨v, hv, rfl⟩)
  · intro h A hA
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hA
    exact h v hv

/-! ## Kripke models -/

/-- A Kripke model [Trufas2024, §3.4]. -/
structure Kripke (V : Type) where
  World : Type
  le : World → World → Prop
  refl : ∀ w, le w w
  trans : ∀ {u v w}, le u v → le v w → le u w
  val : World → V → Prop
  mono : ∀ {u w}, le u w → ∀ v, val u v → val w v

/-- `A` holds in the world `w`. -/
def Kripke.Forces (K : Kripke V) : K.World → Formula V → Prop
  | w, .var v => K.val w v
  | _, .top => True
  | _, .bot => False
  | w, .and A B => K.Forces w A ∧ K.Forces w B
  | w, .or A B => K.Forces w A ∨ K.Forces w B
  | w, .imp A B => ∀ w', K.le w w' → K.Forces w' A → K.Forces w' B

theorem Kripke.Forces.mono {K : Kripke V} {A : Formula V} {u w : K.World} (h : K.Forces u A)
    (hle : K.le u w) : K.Forces w A := by
  induction A with
  | var v => exact K.mono hle v h
  | top => trivial
  | bot => exact h
  | and A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or A B ihA ihB => exact h.elim (fun h => .inl (ihA h)) (fun h => .inr (ihB h))
  | imp A B _ _ => exact fun w' hw' => h w' (K.trans hle hw')

/-- What is derived holds in every Kripke model. -/
theorem Entails.sound {Γ : List (Formula V)} {A : Formula V} (h : Entails Γ A) (K : Kripke V) :
    ∀ w, (∀ B ∈ Γ, K.Forces w B) → K.Forces w A := by
  have cons : ∀ {Γ : List (Formula V)} {A : Formula V} {w : K.World}, K.Forces w A →
      (∀ B ∈ Γ, K.Forces w B) → ∀ B ∈ A :: Γ, K.Forces w B := by
    intro Γ A w hA hΓ B hB
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hA
    · exact hΓ B hB
  induction h with
  | hyp h => exact fun w hΓ => hΓ _ h
  | topI => exact fun _ _ => trivial
  | botE _ ih => exact fun w hΓ => (ih w hΓ).elim
  | andI _ _ ih₁ ih₂ => exact fun w hΓ => ⟨ih₁ w hΓ, ih₂ w hΓ⟩
  | andE₁ _ ih => exact fun w hΓ => (ih w hΓ).1
  | andE₂ _ ih => exact fun w hΓ => (ih w hΓ).2
  | orI₁ _ ih => exact fun w hΓ => .inl (ih w hΓ)
  | orI₂ _ ih => exact fun w hΓ => .inr (ih w hΓ)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact fun w hΓ => (ih w hΓ).elim (fun h => ih₁ w (cons h hΓ)) (fun h => ih₂ w (cons h hΓ))
  | impI _ ih => exact fun w hΓ w' hw h => ih w' (cons h fun B hB => (hΓ B hB).mono hw)
  | impE _ _ ih₁ ih₂ => exact fun w hΓ => ih₁ w hΓ w (K.refl w) (ih₂ w hΓ)

theorem forces_all {K : Kripke V} {w : K.World} {L : List (Formula V)} :
    K.Forces w (.all L) ↔ ∀ A ∈ L, K.Forces w A := by
  induction L with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | cons A L ih =>
    constructor
    · intro h B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact h.1
      · exact ih.1 h.2 B hB
    · intro h
      exact ⟨h A List.mem_cons_self, ih.2 fun B hB => h B (List.mem_cons_of_mem _ hB)⟩

theorem forces_vars {K : Kripke V} {w : K.World} {vs : List V} :
    K.Forces w (.vars vs) ↔ ∀ v ∈ vs, K.val w v := by
  unfold Formula.vars
  rw [forces_all]
  constructor
  · exact fun h v hv => h _ (List.mem_map.2 ⟨v, hv, rfl⟩)
  · intro h A hA
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hA
    exact h v hv

end SSP
