import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CanonicalCylinder
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Certificate

namespace Tests.MUB6CanonicalCylinderRegression
open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover
open QuantumAlgorithm.MUBReducedCover.Canonical

example : Fintype.card Coordinate = 132 := by simp [Coordinate, Slot]
example : Fintype.card ActiveSlot * 2 = 82 := by simp [ActiveSlot]
example : Fintype.card (Fin 5 × Fin 5 × Bool) = 50 := by simp
example : rejectCanonical cylinder () = true := cylinder_accepts
example : check rejectCanonical cylinder (.leaf ()) = true := cylinder_certificate_accepts
example : rejectCanonical root () = false := root_not_accepted
example : check rejectCanonical root (.leaf ()) = false := root_not_accepted
example : cylinder.Contains centerPoint := centerPoint_mem
example (p : Coordinate) : cylinder.lower p < cylinder.upper p := cylinder_positive_width p
example (t : Reduced) (h : cylinder.Contains (coordinates t)) : ¬ Feasible t := cylinder_excludes t h
example (i j : Fin 5) (part : Bool) :
    cylinder.lower (.inr (.inr (i,j)),part) = -1 ∧
    cylinder.upper (.inr (.inr (i,j)),part) = 1 := ⟨rfl,rfl⟩
example (p : Coordinate) (cut : ℚ) :
    check rejectCanonical cylinder (.split p cut (.leaf ()) .unresolved) = false := by
  simp [check]
example (p : Coordinate) :
    check rejectCanonical root (.split p 2 (.leaf ()) (.leaf ())) = false := by
  norm_num [check, root]

-- Evaluations exercise the executable predicate; the theorems above are the proofs.
#eval rejectCanonical cylinder ()
#eval rejectCanonical root ()
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.reconstructFirst_bound
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.no_feasible_near_targets
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.center_accurate
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.rejectCanonical_sound
#print axioms QuantumAlgorithm.MUBReducedCover.Canonical.cylinder_excludes
end Tests.MUB6CanonicalCylinderRegression
