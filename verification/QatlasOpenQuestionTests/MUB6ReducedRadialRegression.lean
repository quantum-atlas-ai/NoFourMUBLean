import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedRadialExclusion
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Strict regression: the two genuinely new unit-circle rejection regions
    are invisible to the old component-only missing-column checker. -/
namespace Tests.MUB6ReducedRadialRegression

open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover


/-- Each retained K entry is very close to zero in both components.
    The reconstructed sixth entry has |z|² ≤ 1/8 < 1. -/
def nearZeroK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), _) => -1 / 20
    | _ => -1
  upper := fun
    | (.inr (.inl _), _) => 1 / 20
    | _ => 1

/-- Each component of the reconstructed sixth K entry lies in [3/4,1],
    whose whole rectangle is OUTSIDE the unit circle. -/
def diagonalK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), _) => 3 / 20
    | _ => -1
  upper := fun
    | (.inr (.inl _), _) => 1 / 5
    | _ => 1

/-- Strict comparison: [0,1]×[0,1] still intersects the circle. -/
def touchingK : Box Coordinate where
  lower := fun
    | (.inr (.inl _), _) => 0
    | _ => -1
  upper := fun
    | (.inr (.inl _), _) => 1 / 5
    | _ => 1

example : rejectMissingLast nearZeroK (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    nearZeroK, Fin.sum_univ_succ]
example : rowNormSqUpper nearZeroK (false, 0) = 1 / 8 := by
  norm_num [rowNormSqUpper, rowCenter, rowRadius, rowLower, rowUpper,
    rowSlot, nearZeroK, Fin.sum_univ_succ]

theorem nearZeroK_radial_accepts : rejectMissingLastRadial nearZeroK (false, 0) = true := by
  norm_num [rejectMissingLastRadial, rowNormSqUpper, rowCenter,
    rowRadius, rowLower, rowUpper, rowSlot, nearZeroK, Fin.sum_univ_succ]
example : rejectMissingLastStrong nearZeroK (false, 0) = true := by
  simp [rejectMissingLastStrong, nearZeroK_radial_accepts]
example : rejectMissingLast nearZeroK (true, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    nearZeroK, Fin.sum_univ_succ]

example : rejectMissingLast diagonalK (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    diagonalK, Fin.sum_univ_succ]
example : rowNormSqLower diagonalK (false, 0) = 9 / 8 := by
  norm_num [rowNormSqLower, rowCenter, rowRadius, rowLower, rowUpper,
    rowSlot, diagonalK, Fin.sum_univ_succ]
example : rejectMissingLastRadial diagonalK (false, 0) = true := by
  norm_num [rejectMissingLastRadial, rowNormSqLower, rowNormSqUpper,
    rowCenter, rowRadius, rowLower, rowUpper,
    rowSlot, diagonalK, Fin.sum_univ_succ]

example : rejectMissingLastRadial touchingK (false, 0) = false := by
  norm_num [rejectMissingLastRadial, rowNormSqLower, rowNormSqUpper,
    rowCenter, rowRadius, rowLower, rowUpper,
    rowSlot, touchingK, Fin.sum_univ_succ]
example : rejectMissingLastRadial root (false, 0) = false := by
  norm_num [rejectMissingLastRadial, rowNormSqLower, rowNormSqUpper,
    rowCenter, rowRadius, rowLower, rowUpper, rowSlot, root,
    Fin.sum_univ_succ]

example (t : Reduced) (hbox : nearZeroK.Contains (coordinates t)) :
    ¬ Feasible t := rejectMissingLastRadial_sound nearZeroK (false, 0)
    t nearZeroK_radial_accepts hbox

example (c : Certificate Coordinate RowWitness)
    (hc : check rejectMissingLastStrong root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_radial_certificate c hc

#print axioms QuantumAlgorithm.MUBReducedCover.rejectMissingLastRadial_sound
#print axioms QuantumAlgorithm.MUBReducedCover.rejectMissingLastStrong_sound
#print axioms QuantumAlgorithm.MUBReducedCover.not_fourBasesExist_of_radial_certificate

end Tests.MUB6ReducedRadialRegression
