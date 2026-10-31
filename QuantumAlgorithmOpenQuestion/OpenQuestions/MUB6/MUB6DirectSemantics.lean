import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectPair
import QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MUBNormalization.MUBNormalization
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters

namespace QuantumAlgorithm.MUB6Phase.Exact

def InDomain (a : Fin 48) (θ : Fin 5 → ℝ) : Prop :=
  ∀ j, |θ j - (center a j : ℝ)| ≤ (smallRadius : ℝ)

set_option maxRecDepth 65536 in
theorem centers_bounded : ∀ a : Fin 48, ∀ j : Fin 5, |center a j| ≤ (7/2 : ℚ) := by
  decide +kernel

theorem center_difference_bound (a b : Fin 48) (j : Fin 5) :
    |(center b j : ℝ) - (center a j : ℝ)| ≤ 7 := by
  have ha : |(center a j : ℝ)| ≤ 7/2 := by
    simpa using (Rat.cast_mono (K := ℝ) (centers_bounded a j))
  have hb : |(center b j : ℝ)| ≤ 7/2 := by
    simpa using (Rat.cast_mono (K := ℝ) (centers_bounded b j))
  calc
    _ ≤ |(center b j : ℝ)| + |(center a j : ℝ)| := abs_sub _ _
    _ ≤ 7 := by linarith

theorem polynomial_norm_gap (a b : Fin 48) (hp : PairPass a b) :
    (enclosureError : ℝ) + 1/20 <
      ‖polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ))‖ := by
  rw [← cast_overlap]
  rcases hp with hr | hi
  · have h : (enclosureError : ℝ)+1/20 < |((overlapQ a b).1 : ℝ)| := by
      simpa using (Rat.cast_strictMono (K := ℝ) hr)
    exact h.trans_le (Complex.abs_re_le_norm (cast (overlapQ a b)))
  · have h : (enclosureError : ℝ)+1/20 < |((overlapQ a b).2 : ℝ)| := by
      simpa using (Rat.cast_strictMono (K := ℝ) hi)
    exact h.trans_le (Complex.abs_im_le_norm (cast (overlapQ a b)))

/-- The finite check now controls actual continuous vectors in both closed domains. -/
theorem checked_raw_gap (a b : Fin 48) (hp : PairPass a b)
    (α β : Fin 5 → ℝ) (hα : InDomain a α) (hβ : InDomain b β) :
    (1 : ℝ)/20 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (phaseVector α) (phaseVector β)‖ := by
  have h := pair_enclosure α β (fun j => (center a j : ℝ))
    (fun j => (center b j : ℝ)) (fun _ => (smallRadius : ℝ))
    (fun _ => (smallRadius : ℝ)) hα hβ (center_difference_bound a b)
  have he : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (phaseVector α) (phaseVector β) -
      polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ))‖ ≤
      (enclosureError : ℝ) := by
    convert h using 1
    simp [enclosureError]
    ring
  have hg := polynomial_norm_gap a b hp
  have ht := norm_sub_norm_le
    (polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ)))
    (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (phaseVector α) (phaseVector β))
  rw [norm_sub_rev] at ht
  linarith

noncomputable def unitVector (θ : Fin 5 → ℝ) : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
  fun i => (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) * phaseVector θ i

theorem unitVector_inner (α β : Fin 5 → ℝ) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β) =
      (1/6 : ℂ) * QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (phaseVector α) (phaseVector β) := by
  change QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) * phaseVector α i)
    (fun i => (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) * phaseVector β i) = _
  rw [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.inner_rephase]
  simp only [Complex.conj_ofReal,← pow_two,
    ← Complex.ofReal_pow,QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq]
  norm_num

theorem unitVector_normalized (θ : Fin 5 → ℝ) : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Normalized (unitVector θ) := by
  apply (normalized_iff_inner_self _).mpr
  rw [unitVector_inner,phase_inner]
  norm_num [phase]

theorem checked_unit_gap (a b : Fin 48) (hp : PairPass a b)
    (α β : Fin 5 → ℝ) (hα : InDomain a α) (hβ : InDomain b β) :
    (1 : ℝ)/120 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β)‖ := by
  have h := checked_raw_gap a b hp α β hα hβ
  rw [unitVector_inner,norm_mul]
  norm_num
  linarith

end QuantumAlgorithm.MUB6Phase.Exact
