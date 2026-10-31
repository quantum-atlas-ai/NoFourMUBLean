import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ColumnExclusion
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6EntryOnlyLimitation
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Strict consumers for exact six-row column orthogonality bounds. -/
namespace Tests.MUB6ColumnExclusionRegression

open QuantumAlgorithm QuantumAlgorithm.MUBCover

private def nearFlat : Box Coordinate :=
  ⟨fun p => if p.2 then -1 / 100 else 1 / 3,
   fun p => if p.2 then 1 / 100 else 1 / 2⟩

-- Unlike unary squared-norm checking, a coupled column rule detects this box.
example : rejectColumn nearFlat 0 0 1 = true := by
  norm_num [rejectColumn, columnRealLower, rowRealLower, mulLower,
    nearFlat, center, radius]

example : rejectCoupled nearFlat (.inr (0,0,1)) = true := by
  norm_num [rejectCoupled, rejectColumn, columnRealLower,
    rowRealLower, mulLower, nearFlat, center, radius]

-- Orthogonality can only refute distinct columns; this is checked explicitly.
example : rejectColumn nearFlat 0 0 0 = false := by
  simp [rejectColumn]

-- The complete root is not refuted by this single local leaf.
example : rejectColumn root 0 0 1 = false := by
  norm_num [rejectColumn, columnRealLower, rowRealLower, mulLower,
    root, center, radius]

example (t : Triple) (hb : nearFlat.Contains (coordinates t)) : ¬ Feasible t :=
  rejectColumn_sound nearFlat 0 0 1 t (by
    norm_num [rejectColumn, columnRealLower, rowRealLower, mulLower,
      nearFlat, center, radius]) hb

example (c : Certificate Coordinate CoupledWitness)
    (hc : check rejectCoupled root c = true) :
    ¬ QuantumAlgorithm.MUB.FourBasesExist :=
  not_fourBasesExist_of_coupled_certificate c hc

-- The old relaxed flat point is present here, even though its columns are
-- not orthogonal; the new joint-coordinate rule excludes it correctly.
private theorem nearFlat_contains_flat : nearFlat.Contains flatCoordinates := by
  have hsq : (Real.sqrt ((1 : ℝ)/6)) ^ 2 = (1 : ℝ)/6 :=
    Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt ((1 : ℝ)/6) := Real.sqrt_nonneg _
  have hlo : (1 : ℝ)/3 ≤ Real.sqrt ((1 : ℝ)/6) := by nlinarith
  have hhi : Real.sqrt ((1 : ℝ)/6) ≤ (1 : ℝ)/2 := by nlinarith
  intro ⟨e, part⟩
  cases part
  · simpa [nearFlat, flatCoordinates, flatEntry] using And.intro hlo hhi
  · norm_num [nearFlat, flatCoordinates, flatEntry]

example (e : Entry) : rejectEntry nearFlat e ≠ true :=
  rejectEntry_ne_true_of_contains_flat nearFlat e nearFlat_contains_flat

#print axioms QuantumAlgorithm.MUBCover.real_mul_deviation
#print axioms QuantumAlgorithm.MUBCover.mulLower_sound
#print axioms QuantumAlgorithm.MUBCover.columnRealLower_sound
#print axioms QuantumAlgorithm.MUBCover.unitary_column_real_zero
#print axioms QuantumAlgorithm.MUBCover.rejectColumn_sound
#print axioms QuantumAlgorithm.MUBCover.rejectCoupled_sound
#print axioms QuantumAlgorithm.MUBCover.not_fourBasesExist_of_coupled_certificate

end Tests.MUB6ColumnExclusionRegression
