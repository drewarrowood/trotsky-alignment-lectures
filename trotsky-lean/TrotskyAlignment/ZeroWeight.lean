/-!
# Lecture II support: stakeholders with weight zero

Sentence supported (trotsky-lectures.md, Lecture II):
"Conitzer and colleagues define the stakeholders as the people 'who will be
affected by an AI system'; they also note that anonymity forbids 'any kind of
weighted voting' and then float violating it. A stakeholder whose weight is
zero can say anything at all: the reward does not move."

Gap (honest note): RLHF does not literally compute a weighted approval sum;
the reward model is fitted to rater comparisons (Conitzer et al. §2.2). The
model here is the cardinal aggregation W of their §6.1 in its simplest
(weighted-sum) form. People absent from the rater pool are represented here
as weight 0; in the real pipeline they are simply not in the data, which is
the same thing for the arithmetic and worse for the record.
-/
namespace TrotskyAlignment.ZeroWeight

/-- A ballot scores each alternative; a voter is (weight, ballot). -/
def score {α : Type} : List (Nat × (α → Nat)) → α → Nat
  | [], _ => 0
  | (w, b) :: vs, x => w * b x + score vs x

/-- Changing the ballot of a zero-weight voter never changes any score. -/
theorem zero_weight_irrelevant {α : Type} (pre post : List (Nat × (α → Nat)))
    (b b' : α → Nat) (x : α) :
    score (pre ++ (0, b) :: post) x = score (pre ++ (0, b') :: post) x := by
  induction pre with
  | nil => simp [score]
  | cons v vs ih =>
    obtain ⟨w, c⟩ := v
    simp [score, ih]

/-- Two alternatives for the reward: who bears the cost. -/
inductive Alt | payRaters | cutCost deriving DecidableEq, Repr

/-- Raters hired through a platform (weight 1) and affected people outside the pool (weight 0). -/
def rater : Alt → Nat
  | .payRaters => 0
  | .cutCost => 1

def affected : Alt → Nat
  | .payRaters => 1
  | .cutCost => 0

/-- Two raters in the pool, three affected people outside it. -/
def pool : List (Nat × (Alt → Nat)) :=
  [(1, rater), (1, rater), (0, affected), (0, affected), (0, affected)]

/-- The same five people, counted anonymously (everyone weight 1). -/
def everyone : List (Nat × (Alt → Nat)) :=
  [(1, rater), (1, rater), (1, affected), (1, affected), (1, affected)]

/-- With the pool, `cutCost` wins; counted anonymously, `payRaters` wins. -/
theorem winner_flips :
    score pool .payRaters < score pool .cutCost ∧
    score everyone .cutCost < score everyone .payRaters := by
  decide

end TrotskyAlignment.ZeroWeight
