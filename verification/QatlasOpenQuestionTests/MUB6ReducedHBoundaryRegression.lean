import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedHBoundary
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Strict research regression: H-boundary radial leaves use exact reconstructed
    row and column entries, unlike the older K/L missing-column leaves. -/
namespace Tests.MUB6ReducedHBoundaryRegression

open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover


/-- Four independent H entries around -1/4 make 1+their sum nearly zero.
    The complete closed rectangle has squared modulus at most 2/25. -/
def nearZeroH : Box Coordinate where
  lower := fun
    | (.inl _, false) => -3 / 10
    | (.inl _, true) => -1 / 20
    | _ => -1
  upper := fun
    | (.inl _, false) => -1 / 5
    | (.inl _, true) => 1 / 20
    | _ => 1

/-- Both real and imaginary reconstructed coordinates stay within [0.74,0.76].
    Each alone permits unit modulus; jointly their squared sum is >1. -/
def diagonalH : Box Coordinate where
  lower := fun
    | (.inl _, false) => -13 / 200
    | (.inl _, true) => 37 / 200
    | _ => -1
  upper := fun
    | (.inl _, false) => -12 / 200
    | (.inl _, true) => 38 / 200
    | _ => 1

/-- The induced closed target rectangle [0,1]×[0,1] touches the circle. -/
def touchingH : Box Coordinate where
  lower := fun
    | (.inl _, false) => -1 / 4
    | (.inl _, true) => 0
    | _ => -1
  upper := fun
    | (.inl _, false) => 0
    | (.inl _, true) => 1 / 4
    | _ => 1

example : hNormSqUpper nearZeroH (false, 0) = 2 / 25 := by
  norm_num [hNormSqUpper, hCenter, hRadius, hLower, hUpper, hSlot,
    nearZeroH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial nearZeroH (false, 0) = true := by
  norm_num [rejectHBoundaryRadial, hNormSqUpper, hCenter, hRadius,
    hLower, hUpper, hSlot, nearZeroH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial nearZeroH (true, 2) = true := by
  norm_num [rejectHBoundaryRadial, hNormSqUpper, hCenter, hRadius,
    hLower, hUpper, hSlot, nearZeroH, Fin.sum_univ_succ]
example : rejectMissingLast nearZeroH (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    nearZeroH, Fin.sum_univ_succ]
example : hNormSqLower diagonalH (false, 1) = 1369 / 1250 := by
  norm_num [hNormSqLower, hCenter, hRadius, hLower, hUpper,
    hSlot, diagonalH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial diagonalH (false, 1) = true := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hCenter, hRadius,
    hLower, hUpper, hSlot, diagonalH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial diagonalH (true, 1) = true := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hCenter, hRadius,
    hLower, hUpper, hSlot, diagonalH, Fin.sum_univ_succ]
example : rejectMissingLast diagonalH (true, 3) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    diagonalH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial touchingH (false, 0) = false := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hNormSqUpper,
    hCenter, hRadius, hLower, hUpper, hSlot, touchingH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial touchingH (true, 0) = false := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hNormSqUpper,
    hCenter, hRadius, hLower, hUpper, hSlot, touchingH, Fin.sum_univ_succ]
example : rejectHBoundaryRadial root (false, 0) = false := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hNormSqUpper,
    hCenter, hRadius, hLower, hUpper, hSlot, root, Fin.sum_univ_succ]
example : rejectHBoundaryRadial root (true, 0) = false := by
  norm_num [rejectHBoundaryRadial, hNormSqLower, hNormSqUpper,
    hCenter, hRadius, hLower, hUpper, hSlot, root, Fin.sum_univ_succ]

example (t : Reduced) (hb : nearZeroH.Contains (coordinates t)) :
    ¬ Feasible t :=
  rejectHBoundaryRadial_sound nearZeroH (false, 0) t
    (by norm_num [rejectHBoundaryRadial, hNormSqUpper, hCenter, hRadius,
      hLower, hUpper, hSlot, nearZeroH, Fin.sum_univ_succ]) hb

example (t : Reduced) (hb : diagonalH.Contains (coordinates t)) :
    ¬ Feasible t :=
  rejectHBoundaryRadial_sound diagonalH (true, 2) t
    (by norm_num [rejectHBoundaryRadial, hNormSqLower, hCenter, hRadius,
      hLower, hUpper, hSlot, diagonalH, Fin.sum_univ_succ]) hb

example (c : Certificate Coordinate HPlusMissingWitness)
    (hc : check rejectHPlusMissing root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_hBoundary_certificate c hc

#print axioms QuantumAlgorithm.MUBReducedCover.hBoundary_normSq
#print axioms QuantumAlgorithm.MUBReducedCover.rejectHBoundaryRadial_sound
#print axioms QuantumAlgorithm.MUBReducedCover.rejectHPlusMissing_sound
#print axioms QuantumAlgorithm.MUBReducedCover.not_fourBasesExist_of_hBoundary_certificate

end Tests.MUB6ReducedHBoundaryRegression
