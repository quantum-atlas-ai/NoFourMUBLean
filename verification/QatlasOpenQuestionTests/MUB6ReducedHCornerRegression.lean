import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedHCorner
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
A checkerboard ±1 retained H corner has entry moduli exactly one and
row/column sums zero. Its eight individually reconstructed boundary
entries are all -1, hence on the circle, but the jointly reconstructed
bottom-right entry is +3 and violates unit modulus. The new checker
rejects this box when all eight older H boundary rules are inconclusive.
-/
namespace Tests.MUB6ReducedHCornerRegression

open QuantumAlgorithm QuantumAlgorithm.MUBReducedCover


def checkerboardP (i j : Fin 4) : ℂ :=
  if i.val % 2 = j.val % 2 then 1 else -1

def checkerboardH : Box Coordinate where
  lower := fun
    | (.inl (i,j), false) => if i.val % 2 = j.val % 2 then 1 else -1
    | (.inl _, true) => 0
    | _ => -1
  upper := fun
    | (.inl (i,j), false) => if i.val % 2 = j.val % 2 then 1 else -1
    | (.inl _, true) => 0
    | _ => 1

example (i j : Fin 4) : Complex.normSq (checkerboardP i j) = 1 := by
  by_cases h : i.val % 2 = j.val % 2
  · simp [checkerboardP, h]
  · simp [checkerboardP, h]

example (i : Fin 4) : (∑ j : Fin 4, checkerboardP i j) = 0 := by
  fin_cases i <;> norm_num [checkerboardP, Fin.sum_univ_succ]

example (j : Fin 4) : (∑ i : Fin 4, checkerboardP i j) = 0 := by
  fin_cases j <;> norm_num [checkerboardP, Fin.sum_univ_succ]

example : hCornerNormSqLower checkerboardH = 9 := by
  norm_num [hCornerNormSqLower, hCornerCenter, hCornerRadius,
    hCornerLower, hCornerUpper, checkerboardH, Fin.sum_univ_succ]

example : rejectHCorner checkerboardH = true := by
  norm_num [rejectHCorner, hCornerNormSqLower, hCornerCenter, hCornerRadius,
    hCornerLower, hCornerUpper, checkerboardH, Fin.sum_univ_succ]

example (w : HBoundaryWitness) :
    rejectHBoundaryRadial checkerboardH w = false := by
  rcases w with ⟨which,i⟩
  cases which <;> fin_cases i <;>
    norm_num [rejectHBoundaryRadial, hNormSqLower, hNormSqUpper,
      hCenter, hRadius, hLower, hUpper, hSlot,
      checkerboardH, Fin.sum_univ_succ]

example : rejectMissingLast checkerboardH (false, 0) = false := by
  norm_num [rejectMissingLast, rowLower, rowUpper, rowSlot,
    checkerboardH, Fin.sum_univ_succ]

example : rejectHComplete checkerboardH (.inr ()) = true := by
  norm_num [rejectHComplete, rejectHCorner, hCornerNormSqLower,
    hCornerCenter, hCornerRadius, hCornerLower, hCornerUpper,
    checkerboardH, Fin.sum_univ_succ]

example (t : Reduced) (hb : checkerboardH.Contains (coordinates t)) :
    ¬ Feasible t :=
  rejectHCorner_sound checkerboardH t
    (by norm_num [rejectHCorner, hCornerNormSqLower,
      hCornerCenter, hCornerRadius, hCornerLower, hCornerUpper,
      checkerboardH, Fin.sum_univ_succ]) hb

example (c : Certificate Coordinate HCompleteWitness)
    (hc : check rejectHComplete root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_hComplete_certificate c hc

#print axioms QuantumAlgorithm.MUBReducedCover.hCorner_normSq
#print axioms QuantumAlgorithm.MUBReducedCover.rejectHCorner_sound
#print axioms QuantumAlgorithm.MUBReducedCover.rejectHComplete_sound
#print axioms QuantumAlgorithm.MUBReducedCover.not_fourBasesExist_of_hComplete_certificate

end Tests.MUB6ReducedHCornerRegression
