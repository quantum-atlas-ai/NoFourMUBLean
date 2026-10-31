import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ColumnBilateral
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge

/-! Strict signed real and imaginary interval enclosure consumers. -/
namespace Tests.MUB6ColumnBilateralRegression

open QuantumAlgorithm QuantumAlgorithm.MUBCover

/-- Columns 0 and 1 have uniformly opposite real signs. -/
private def oppositeReal : Box Coordinate :=
  ⟨fun p => if p.2 then -1 / 100
            else if p.1.2.2 = 0 then 1 / 3 else -1 / 2,
   fun p => if p.2 then 1 / 100
            else if p.1.2.2 = 0 then 1 / 2 else -1 / 3⟩

/-- Column 0 points mainly along +Re; column 1 mainly along +Im. -/
private def imaginaryPos : Box Coordinate :=
  ⟨fun p => if p.1.2.2 = 1 then
              (if p.2 then 1 / 3 else -1 / 100)
            else (if p.2 then -1 / 100 else 1 / 3),
   fun p => if p.1.2.2 = 1 then
              (if p.2 then 1 / 2 else 1 / 100)
            else (if p.2 then 1 / 100 else 1 / 2)⟩

-- New upper-real rule catches a region missed by the previous lower-only rule.

example : columnRealUpper oppositeReal 0 0 1 < 0 := by
  norm_num [columnRealUpper, rowRealUpper, mulUpper,
    oppositeReal, center, radius]

example : rejectColumnBilateral oppositeReal 0 0 1 = true := by
  norm_num [rejectColumnBilateral, columnRealLower, rowRealLower, mulLower,
    columnRealUpper, rowRealUpper, mulUpper, oppositeReal, center, radius]

-- Both orientations of imaginary inner product get a certified sign.
example : 0 < columnImagLower imaginaryPos 0 0 1 := by
  norm_num [columnImagLower, rowImagLower, mulLower, mulUpper,
    imaginaryPos, center, radius]

example : columnImagUpper imaginaryPos 0 1 0 < 0 := by
  norm_num [columnImagUpper, rowImagUpper, mulLower, mulUpper,
    imaginaryPos, center, radius]

example : rejectColumnBilateral imaginaryPos 0 0 1 = true := by
  norm_num [rejectColumnBilateral, columnRealLower, rowRealLower, mulLower,
    columnRealUpper, rowRealUpper, mulUpper, columnImagLower,
    rowImagLower, imaginaryPos, center, radius]

-- The previous G13 positive-real-only test misses BOTH signed cases.
example : rejectColumn oppositeReal 0 0 1 = false := by
  norm_num [rejectColumn, columnRealLower, rowRealLower, mulLower,
    oppositeReal, center, radius]

example : rejectColumn imaginaryPos 0 0 1 = false := by
  norm_num [rejectColumn, columnRealLower, rowRealLower, mulLower,
    imaginaryPos, center, radius]

example : rejectColumnBilateral root 0 0 1 = false := by
  norm_num [rejectColumnBilateral, columnRealLower, rowRealLower, mulLower,
    columnRealUpper, rowRealUpper, mulUpper, columnImagLower,
    rowImagLower, columnImagUpper, rowImagUpper, root, center, radius]

example : rejectColumnBilateral oppositeReal 0 0 0 = false := by
  simp [rejectColumnBilateral]

example (c : Certificate Coordinate CoupledWitness)
    (hc : check rejectCoupledBilateral root c = true) :
    ¬ QuantumAlgorithm.MUB.FourBasesExist :=
  not_fourBasesExist_of_bilateral_certificate c hc

#print axioms QuantumAlgorithm.MUBCover.mulUpper_sound
#print axioms QuantumAlgorithm.MUBCover.columnRealUpper_sound
#print axioms QuantumAlgorithm.MUBCover.columnImagLower_sound
#print axioms QuantumAlgorithm.MUBCover.columnImagUpper_sound
#print axioms QuantumAlgorithm.MUBCover.unitary_column_imag_zero
#print axioms QuantumAlgorithm.MUBCover.rejectColumnBilateral_sound
#print axioms QuantumAlgorithm.MUBCover.not_fourBasesExist_of_bilateral_certificate

end Tests.MUB6ColumnBilateralRegression
