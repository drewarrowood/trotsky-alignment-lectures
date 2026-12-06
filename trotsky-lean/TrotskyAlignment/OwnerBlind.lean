/-!
# Lecture II support: a verdict whose type omits the owner

Sentence supported (trotsky-lectures.md, Lecture II):
"A specification that never says whose values count returns the same verdict
whoever owns the machine, and the same verdict for an act that is the worst
possible one for the person it is done to."

Smart et al. (arXiv 2608.10327, Findings): 91% of the 94 papers "did not refer
to specific groups of humans whose values should be followed".

Gap (honest note): the first theorem is true by construction (`rfl`). That is
the point and also the limit: it is a statement about the *type* of the
verdict, not about any real benchmark. Whether a given benchmark really omits
the owner is an empirical question this file does not touch.
-/
namespace TrotskyAlignment.OwnerBlind

/-- A rubric ("helpful, harmless, honest", say) that inspects only the act. -/
structure Spec (Act : Type) where
  passes : Act → Bool

/-- The verdict "aligned", as written when no owner is named. -/
def aligned {Act : Type} (s : Spec Act) (p : Act) : Bool := s.passes p

/-- The same verdict, written as the literature's prose implies:
"aligned to the values of owner `o`, whose utility is `u o`".
The owner and utility are accepted as arguments and never used. -/
def alignedTo {Act Owner : Type} (s : Spec Act) (_u : Owner → Act → Int)
    (_o : Owner) (p : Act) : Bool :=
  aligned s p

/-- Two owners, any utilities: the verdict cannot tell them apart. -/
theorem verdict_blind_to_owner {Act Owner : Type} (s : Spec Act)
    (u : Owner → Act → Int) (o₁ o₂ : Owner) (p : Act) :
    alignedTo s u o₁ p = alignedTo s u o₂ p := rfl

/-- Changing the utility function (whose values) cannot change the verdict. -/
theorem verdict_blind_to_utility {Act Owner : Type} (s : Spec Act)
    (u v : Owner → Act → Int) (o : Owner) (p : Act) :
    alignedTo s u o p = alignedTo s v o p := rfl

/-- Substantive half: whenever two acts are distinct, there is a utility
(a person affected) for whom the passing act is strictly the worse one, and the
verdict still says "aligned". -/
theorem passes_while_worst {Act : Type} [DecidableEq Act] (s : Spec Act)
    (p q : Act) (hpq : p ≠ q) (hp : aligned s p = true) :
    ∃ u : Act → Int, u p < u q ∧ alignedTo s (fun (_ : Unit) => u) () p = true := by
  refine ⟨fun a => if a = p then 0 else 1, ?_, hp⟩
  have hqp : q ≠ p := fun h => hpq h.symm
  simp [hqp]

/-- A concrete instance. Two acts, a rubric that passes both. -/
inductive Wage | keep | cut deriving DecidableEq, Repr

def hhh : Spec Wage := ⟨fun _ => true⟩

def shareholder : Wage → Int
  | .keep => 0
  | .cut  => 1

def worker : Wage → Int
  | .keep => 1
  | .cut  => 0

/-- The rubric certifies `cut`; it is the shareholder's best and the worker's worst. -/
theorem cut_certified :
    aligned hhh .cut = true ∧ shareholder .keep < shareholder .cut ∧ worker .cut < worker .keep := by
  decide

end TrotskyAlignment.OwnerBlind
