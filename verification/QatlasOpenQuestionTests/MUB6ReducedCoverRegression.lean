import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedCover
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Certificate

/-! Regression for the lossless 132-dimensional closed-box kernel and the
    unit-modulus obstruction on eliminated K/L last-column entries. -/
namespace Tests.MUB6ReducedCoverRegression

open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover


example : Fintype.card Coordinate = 132 := by
  norm_num [Coordinate, Slot]

example (t : Reduced) (ht : Feasible t) :
    root.Contains (coordinates t) := root_contains t ht

example (c : Certificate Coordinate RowWitness)
    (hc : check rejectMissingLast root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_missing_last_certificate c hc

-- Five K-row real parts all >= 1/2 force the eliminated sixth entry
-- to have real part <= -5/2, impossible for modulus one.
def positiveK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), false) => 1 / 2
    | _ => -1
  upper := fun _ => 1
-- Strict inequality is essential: the same lower envelope at exactly one
-- gives no contradiction and must not be accepted.
def touchingK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), false) => 1 / 5
    | _ => -1
  upper := fun _ => 1

def negativeK : Box Coordinate where
  lower := fun _ => -1
  upper := fun
    | (.inr (.inl _), false) => -1 / 2
    | _ => 1

def imaginaryK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), true) => 1 / 2
    | _ => -1
  upper := fun _ => 1

example : rejectMissingLast root (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, root, Fin.sum_univ_succ]
example : rejectMissingLast positiveK (false, 0) = true := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, positiveK, Fin.sum_univ_succ]
example : rejectMissingLast positiveK (true, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, positiveK, Fin.sum_univ_succ]
example : rejectMissingLast touchingK (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, touchingK, Fin.sum_univ_succ]
example : rejectMissingLast negativeK (false, 0) = true := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, negativeK, Fin.sum_univ_succ]
example : rejectMissingLast imaginaryK (false, 0) = true := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot, imaginaryK, Fin.sum_univ_succ]
example : check rejectMissingLast root
    (.unresolved : Certificate Coordinate RowWitness) = false := by decide

-- A genuine feasible point, if one existed, cannot inhabit this test box.
example (t : Reduced) (ht : positiveK.Contains (coordinates t)) :
    ¬ Feasible t := rejectMissingLast_sound positiveK (false, 0) t
    (by norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
      positiveK, Fin.sum_univ_succ]) ht

#print axioms QuantumAlgorithm.MUBReducedCover.root_contains
#print axioms QuantumAlgorithm.MUBReducedCover.missing_last_normSq
#print axioms QuantumAlgorithm.MUBReducedCover.missing_last_component_bounds
#print axioms QuantumAlgorithm.MUBReducedCover.rowLower_sound
#print axioms QuantumAlgorithm.MUBReducedCover.rowUpper_sound
#print axioms QuantumAlgorithm.MUBReducedCover.rejectMissingLast_sound
#print axioms QuantumAlgorithm.MUBReducedCover.not_fourBasesExist_of_missing_last_certificate

end Tests.MUB6ReducedCoverRegression
