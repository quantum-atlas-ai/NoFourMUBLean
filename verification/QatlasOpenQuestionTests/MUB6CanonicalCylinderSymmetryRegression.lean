import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CanonicalCylinderSymmetry
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

namespace Tests.MUB6CanonicalCylinderSymmetryRegression
open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover
open QuantumAlgorithm.MUBReducedCover.Canonical

example (Z : Matrix (Fin 5) (Fin 5) ℂ)
    (hZ : ∀ i j, |(Z i j).re| ≤ 1 ∧ |(Z i j).im| ≤ 1) :
    cylinder.Contains (coordinates ⟨targetP,targetY,Z⟩) := canonical_fiber_mem Z hZ
example (Y : Matrix (Fin 5) (Fin 5) ℂ)
    (hY : ∀ i j, |(Y i j).re| ≤ 1 ∧ |(Y i j).im| ≤ 1) :
    (swapBox cylinder).Contains (coordinates ⟨targetP,Y,targetY⟩) :=
  swapped_canonical_fiber_mem Y hY
example (t : Reduced) (h : Feasible t) : Feasible (swapOthers t) := feasible_swapOthers t h
example (p : Coordinate) : swapCoordinate (swapCoordinate p) = p := swapCoordinate_involutive p
example (b : Box Coordinate) : swapBox (swapBox b) = b := swapBox_involutive b
example : rejectEitherOrder cylinder false = true := cylinder_accepts
example : rejectEitherOrder cylinder true = false := cylinder_wrong_order
example : rejectEitherOrder (swapBox cylinder) true = true := swapped_cylinder_accepts
example : rejectEitherOrder (swapBox cylinder) false = false := cylinder_wrong_order
example (reverse : Bool) : rejectEitherOrder root reverse = false := root_neither_order reverse
example (i j : Fin 5) (part : Bool) :
    (swapBox cylinder).lower (.inr (.inl (i,j)),part) = -1 ∧
    (swapBox cylinder).upper (.inr (.inl (i,j)),part) = 1 := ⟨rfl,rfl⟩
example (t : Reduced) (h : (swapBox cylinder).Contains (coordinates t)) : ¬ Feasible t :=
  swapped_cylinder_excludes t h

example : (swapBox cylinder).Contains (coordinates ⟨targetP,0,targetY⟩) :=
  swapped_canonical_fiber_mem 0 (by intro i j; norm_num)
example : ¬ cylinder.Contains (coordinates ⟨targetP,0,targetY⟩) := swapped_zero_fiber_outside

#eval rejectEitherOrder cylinder false
#eval rejectEitherOrder cylinder true
#eval rejectEitherOrder (swapBox cylinder) false
#eval rejectEitherOrder (swapBox cylinder) true
#eval rejectEitherOrder root false
#eval rejectEitherOrder root true
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.canonical_fiber_mem
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.feasible_swapOthers
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.rejectEitherOrder_sound
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.swapped_cylinder_excludes
end Tests.MUB6CanonicalCylinderSymmetryRegression
