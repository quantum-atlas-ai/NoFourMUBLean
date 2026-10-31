import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RationalPhase
import QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters.MUB6DirectCenters
import QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.MUB6A119Certificate
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters

namespace QuantumAlgorithm.MUB6Phase.Exact

def overlapQ (a b : Fin 48) : QComplex :=
  (1 + ∑ j : Fin 5, (qPolynomial (center b j - center a j)).1,
       ∑ j : Fin 5, (qPolynomial (center b j - center a j)).2)

theorem cast_overlap (a b : Fin 48) : cast (overlapQ a b) =
    polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ)) := by
  have he : cast (overlapQ a b) =
      1 + ∑ j : Fin 5, cast (qPolynomial (center b j-center a j)) := by
    apply Complex.ext <;> simp [cast,overlapQ]
  rw [he]
  simp only [cast_polynomial,Rat.cast_sub,polynomialOverlap]

def enclosureError : ℚ := 10 * smallRadius + 5 / 100000000

def PairPass (a b : Fin 48) : Prop :=
  enclosureError + 1/20 < |(overlapQ a b).1| ∨
  enclosureError + 1/20 < |(overlapQ a b).2|
instance (a b : Fin 48) : Decidable (PairPass a b) := inferInstanceAs (Decidable (_ ∨ _))

def RowPass (a : Fin 48) : Prop :=
  ∀ b : Fin 48, a ≤ b → QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge a b ∨ PairPass a b
instance (a : Fin 48) : Decidable (RowPass a) :=
  inferInstanceAs (Decidable (∀ b : Fin 48, a ≤ b → QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge a b ∨ PairPass a b))
end QuantumAlgorithm.MUB6Phase.Exact
