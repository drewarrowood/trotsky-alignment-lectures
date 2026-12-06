/-!
# Lecture III support: aligned to the specifier vs aligned to the affected

Sentence supported (trotsky-lectures.md, Lecture III):
"An agent perfectly aligned to whoever writes the specification is aligned to
the people it acts on if and only if, on the actions available, the two rank
things the same way; where they disagree, perfect obedience to the specifier
is a guaranteed loss for the affected."

Gap (honest note): `orderAgrees` is a *sufficient* condition for transfer of
optimality, and the pairwise theorem shows it cannot be dropped on any pair
where the two strictly disagree. Real systems are not argmax agents over a
listed action set, utilities are not given as integers, and "the affected"
are many people, not one function. The theorem fixes the logic, not the facts.
-/
namespace TrotskyAlignment.SpecifierAffected

/-- `a` is optimal for utility `u` among `acts`. -/
def optimal {α : Type} (u : α → Int) (acts : List α) (a : α) : Prop :=
  a ∈ acts ∧ ∀ b ∈ acts, u b ≤ u a

/-- On `acts`, whenever the specifier weakly prefers `y` to `x`, so do the affected. -/
def orderAgrees {α : Type} (uS uA : α → Int) (acts : List α) : Prop :=
  ∀ x ∈ acts, ∀ y ∈ acts, uS x ≤ uS y → uA x ≤ uA y

/-- Transfer: under order agreement, the specifier's optimum is the affected's optimum. -/
theorem specifier_optimal_is_affected_optimal {α : Type}
    (uS uA : α → Int) (acts : List α) (a : α)
    (h : orderAgrees uS uA acts) (ha : optimal uS acts a) : optimal uA acts a :=
  ⟨ha.1, fun b hb => h b hb a ha.1 (ha.2 b hb)⟩

/-- Failure: on any pair the two strictly disagree about, the specifier's
optimum is not the affected's optimum. -/
theorem conflict_breaks_transfer {α : Type} (uS uA : α → Int) (x y : α)
    (hS : uS x < uS y) (hA : uA y < uA x) :
    optimal uS [x, y] y ∧ ¬ optimal uA [x, y] y := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro b hb
    simp at hb
    rcases hb with rfl | rfl
    · exact Int.le_of_lt hS
    · exact Int.le_refl _
  · intro h
    have := h.2 x (by simp)
    exact absurd this (Int.not_le.mpr hA)

/-- And on that pair the affected's preferred act is strictly better for them. -/
theorem obedience_costs_affected {α : Type} (uS uA : α → Int) (x y : α)
    (hS : uS x < uS y) (hA : uA y < uA x) (a : α) (ha : optimal uS [x, y] a) :
    uA a < uA x := by
  have hay : a = y := by
    rcases ha with ⟨hmem, hle⟩
    simp at hmem
    rcases hmem with rfl | rfl
    · have := hle y (by simp); exact absurd this (Int.not_le.mpr hS)
    · rfl
  subst hay; exact hA

end TrotskyAlignment.SpecifierAffected
