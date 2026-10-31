import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RelativeExclusion
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Strict consumers for actual cross-matrix interval and Boolean certificate rules. -/
namespace Tests.MUB6RelativeRegression

open QuantumAlgorithm

open QuantumAlgorithm.MUBCover

private def tiny : Box Coordinate :=
  ⟨fun _ => -1 / 100, fun _ => 1 / 100⟩

attribute [local simp] rejectRelative rejectExtended rejectEntry
  relativeRealLower relativeRealUpper relativeImagLower relativeImagUpper
  mulLower mulUpper center radius tiny root
  ComplexBox.rejectsUnbiased6TranslatedEither
  ComplexBox.rejectsUnbiased6Translated
  ComplexBox.rejectsUnbiased6TranslatedOutside

-- A small closed region makes every relative overlap much too small.
example : rejectRelative tiny 0 1 0 0 = true := by norm_num
example : rejectRelative tiny 0 2 1 4 = true := by norm_num
example : rejectRelative tiny 1 2 3 5 = true := by norm_num

-- The checker rejects illegal matrix-pair order and never fabricates a pass.
example : rejectRelative tiny 0 0 0 0 = false := by norm_num
example : rejectRelative tiny 2 0 0 0 = false := by norm_num
example : rejectRelative root 0 1 0 0 = false := by norm_num

private def signBox : Box Coordinate :=
  ⟨fun p =>
      if p.2 then -1 / 100
      else if p.1.1 = 1 then -21 / 50 else 2 / 5,
   fun p =>
      if p.2 then 1 / 100
      else if p.1.1 = 1 then -2 / 5 else 21 / 50⟩

attribute [local simp] signBox

-- Each entry has a plausible modulus close to 1/6; the cross matrix does not.
example : rejectEntry signBox (0,0,0) = false := by norm_num
example : rejectEntry signBox (1,0,0) = false := by norm_num
example : rejectRelative signBox 0 1 0 0 = true := by norm_num

example (t : Triple) (hb : tiny.Contains (coordinates t)) :
    ¬ Feasible t :=
  rejectRelative_sound tiny 0 1 0 0 t (by norm_num) hb

example (t : Triple) (hb : signBox.Contains (coordinates t)) :
    ¬ Feasible t :=
  rejectRelative_sound signBox 0 1 0 0 t (by norm_num) hb

example : rejectExtended signBox (.inr (0,1,0,0)) = true := by norm_num

-- Only an ACTUAL accepted whole-root tree would discharge the parent goal.
example (c : Certificate Coordinate ExtendedWitness)
    (hc : check rejectExtended root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_extended_certificate c hc

#print axioms QuantumAlgorithm.MUBCover.relativeOverlap_re
#print axioms QuantumAlgorithm.MUBCover.relativeOverlap_im
#print axioms QuantumAlgorithm.MUBCover.relativeRealLower_sound
#print axioms QuantumAlgorithm.MUBCover.relativeRealUpper_sound
#print axioms QuantumAlgorithm.MUBCover.relativeImagLower_sound
#print axioms QuantumAlgorithm.MUBCover.relativeImagUpper_sound
#print axioms QuantumAlgorithm.MUBCover.relativeOverlap_normSq
#print axioms QuantumAlgorithm.MUBCover.rejectRelative_sound
#print axioms QuantumAlgorithm.MUBCover.rejectExtended_sound
#print axioms QuantumAlgorithm.MUBCover.not_fourBasesExist_of_extended_certificate

end Tests.MUB6RelativeRegression
