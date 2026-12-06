/-!
# Lecture IV support: the right to stop, and my own 1920 sentence

Sentences supported (trotsky-lectures.md, Lecture IV):
1. Mao's condition, recorded in Nietzsche's Lecture V: "the people it acts on
   can check it and stop it." If the halt rule does not read the affected
   party's signal, their demand to stop has no effect; if it gives them a veto,
   it does.
2. Terrorism and Communism (1920), ch. 8: "The militarization of labor, when
   the workers are opposed to it, is the State slavery of Arakeheyev. The
   militarization of labor by the will of the workers themselves is the
   Socialist dictatorship." That sentence classifies by the workers' will. Any
   classifier that sees the will only through a channel that does not depend
   on it cannot tell the two regimes apart.

Gap (honest note): both theorems are elementary. The second is a cousin of
Mao's `no_auditor_detects_inflated_shortfall` (an observation that does not
vary cannot discriminate); I keep it because its object is different: not a
report of output but a report of consent, and the sentence it tests is mine.
The theorem does not say whether the 1920 channel (party, trade unions,
congresses) did or did not depend on the workers' will. That is history, and
it is argued in prose in the lecture.
-/
namespace TrotskyAlignment.StopRight

/-- Who is asking the system to stop. -/
structure Signals where
  owner : Bool
  affected : Bool

/-- A halt rule that never reads the affected party's signal. -/
def ignoresAffected (halt : Signals → Bool) : Prop :=
  ∀ o a a', halt ⟨o, a⟩ = halt ⟨o, a'⟩

/-- If the rule ignores the affected and the system runs when no one objects,
then it runs when only the affected object. -/
theorem affected_cannot_stop (halt : Signals → Bool) (h : ignoresAffected halt)
    (runs : halt ⟨false, false⟩ = false) : halt ⟨false, true⟩ = false := by
  rw [h false true false]; exact runs

/-- A veto for the affected works whatever the owner says. -/
theorem veto_stops (halt : Signals → Bool) (veto : ∀ o, halt ⟨o, true⟩ = true) :
    halt ⟨false, true⟩ = true ∧ halt ⟨true, true⟩ = true :=
  ⟨veto false, veto true⟩

/-- The two regimes named in Terrorism and Communism, ch. 8. -/
inductive Regime | stateSlavery | socialistDictatorship deriving DecidableEq, Repr

/-- The 1920 classification, by the workers' will (`true` = by their will). -/
def byWill : Bool → Regime
  | true => .socialistDictatorship
  | false => .stateSlavery

/-- If the classifier sees the will only through `obs`, and `obs` does not
depend on the will, it returns the same regime in both cases: it cannot apply
the 1920 test. -/
theorem constant_channel_cannot_classify {Obs : Type} (obs : Bool → Obs)
    (classify : Obs → Regime) (hconst : obs true = obs false) :
    classify (obs true) = classify (obs false) := by
  rw [hconst]

/-- Contrapositive form: if the classifier does reproduce the 1920 test
(`classify ∘ obs = byWill`), then the channel must carry the will. -/
theorem faithful_classifier_needs_channel {Obs : Type} (obs : Bool → Obs)
    (classify : Obs → Regime) (hfaith : ∀ w, classify (obs w) = byWill w) :
    obs true ≠ obs false := by
  intro h
  have h1 := hfaith true
  have h2 := hfaith false
  rw [h] at h1
  rw [h1] at h2
  exact absurd h2 (by decide)

end TrotskyAlignment.StopRight
