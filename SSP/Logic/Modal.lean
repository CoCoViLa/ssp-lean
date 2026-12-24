/-!
# The modal logic S4

Formulas, natural deduction and Kripke models, independent of specifications. The
logic is classical, and `□A` says that `A` is necessary. The papers in `papers/` name
S4 but do not define it, so this is the textbook definition: the rule for `□` is
Prawitz's, and the models are reflexive and transitive.
-/

namespace SSP.Modal

inductive Formula (A : Type) where
  | var (a : A)
  | top
  | bot
  | and (F G : Formula A)
  | imp (F G : Formula A)
  | box (F : Formula A)
  deriving DecidableEq, Repr

variable {A : Type}

/-- Natural deduction for S4: `F` follows from the assumptions `Γ`. What follows from
necessary assumptions alone is necessary (`boxI`). -/
inductive S4 : List (Formula A) → Formula A → Prop
  | hyp {Γ : List (Formula A)} {F : Formula A} : F ∈ Γ → S4 Γ F
  | topI {Γ : List (Formula A)} : S4 Γ .top
  | contra {Γ : List (Formula A)} {F : Formula A} : S4 (.imp F .bot :: Γ) .bot → S4 Γ F
  | andI {Γ : List (Formula A)} {F G : Formula A} : S4 Γ F → S4 Γ G → S4 Γ (.and F G)
  | andE₁ {Γ : List (Formula A)} {F G : Formula A} : S4 Γ (.and F G) → S4 Γ F
  | andE₂ {Γ : List (Formula A)} {F G : Formula A} : S4 Γ (.and F G) → S4 Γ G
  | impI {Γ : List (Formula A)} {F G : Formula A} : S4 (F :: Γ) G → S4 Γ (.imp F G)
  | impE {Γ : List (Formula A)} {F G : Formula A} : S4 Γ (.imp F G) → S4 Γ F → S4 Γ G
  | boxI {Γ Δ : List (Formula A)} {F : Formula A} :
      S4 (Δ.map .box) F → Δ.map .box ⊆ Γ → S4 Γ (.box F)
  | boxE {Γ : List (Formula A)} {F : Formula A} : S4 Γ (.box F) → S4 Γ F

/-! ## Conjunctions of lists -/

/-- The conjunction of a list of formulas. -/
def Formula.all : List (Formula A) → Formula A
  | [] => .top
  | F :: L => .and F (all L)

/-- The conjunction of a list of variables. -/
def Formula.vars (as : List A) : Formula A := .all (as.map .var)

theorem s4_all {Γ L : List (Formula A)} : S4 Γ (.all L) ↔ ∀ F ∈ L, S4 Γ F := by
  induction L with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => .topI⟩
  | cons F L ih =>
    rw [Formula.all, List.forall_mem_cons, ← ih]
    exact ⟨fun h => ⟨.andE₁ h, .andE₂ h⟩, fun h => .andI h.1 h.2⟩

theorem s4_vars {Γ : List (Formula A)} {as : List A} :
    S4 Γ (.vars as) ↔ ∀ a ∈ as, S4 Γ (.var a) := by
  rw [Formula.vars, s4_all, List.forall_mem_map]

/-! ## Kripke models -/

/-- A Kripke model of S4: `le u w` says that `w` is possible in `u`. -/
structure Kripke (A : Type) where
  World : Type
  le : World → World → Prop
  refl : ∀ w, le w w
  trans : ∀ {u v w}, le u v → le v w → le u w
  val : World → A → Prop

/-- `F` holds in the world `w`. -/
def Kripke.Holds (K : Kripke A) : K.World → Formula A → Prop
  | w, .var a => K.val w a
  | _, .top => True
  | _, .bot => False
  | w, .and F G => K.Holds w F ∧ K.Holds w G
  | w, .imp F G => K.Holds w F → K.Holds w G
  | w, .box F => ∀ w', K.le w w' → K.Holds w' F

/-- What is derived holds in every Kripke model. -/
theorem S4.sound {Γ : List (Formula A)} {F : Formula A} (h : S4 Γ F) (K : Kripke A) :
    ∀ w, (∀ G ∈ Γ, K.Holds w G) → K.Holds w F := by
  induction h with
  | hyp h => exact fun w hΓ => hΓ _ h
  | topI => exact fun _ _ => trivial
  | contra _ ih =>
    exact fun w hΓ => Classical.byContradiction fun hn => ih w (List.forall_mem_cons.2 ⟨hn, hΓ⟩)
  | andI _ _ ih₁ ih₂ => exact fun w hΓ => ⟨ih₁ w hΓ, ih₂ w hΓ⟩
  | andE₁ _ ih => exact fun w hΓ => (ih w hΓ).1
  | andE₂ _ ih => exact fun w hΓ => (ih w hΓ).2
  | impI _ ih => exact fun w hΓ hF => ih w (List.forall_mem_cons.2 ⟨hF, hΓ⟩)
  | impE _ _ ih₁ ih₂ => exact fun w hΓ => ih₁ w hΓ (ih₂ w hΓ)
  | boxI _ hs ih =>
    intro w hΓ w' hw
    refine ih w' fun G hG => ?_
    obtain ⟨G, hG', rfl⟩ := List.mem_map.1 hG
    exact fun w'' hw' => hΓ _ (hs hG) w'' (K.trans hw hw')
  | boxE _ ih => exact fun w hΓ => ih w hΓ w (K.refl w)

theorem holds_all {K : Kripke A} {w : K.World} {L : List (Formula A)} :
    K.Holds w (.all L) ↔ ∀ F ∈ L, K.Holds w F := by
  induction L with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | cons F L ih => rw [List.forall_mem_cons, ← ih]; exact Iff.rfl

theorem holds_vars {K : Kripke A} {w : K.World} {as : List A} :
    K.Holds w (.vars as) ↔ ∀ a ∈ as, K.val w a := by
  rw [Formula.vars, holds_all, List.forall_mem_map]; exact Iff.rfl

end SSP.Modal
