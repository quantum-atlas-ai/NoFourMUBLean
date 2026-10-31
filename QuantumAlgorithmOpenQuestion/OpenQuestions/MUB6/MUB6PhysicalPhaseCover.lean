import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectDomainEndpoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

namespace QuantumAlgorithm.MUB6Phase.Exact
open MUB

private theorem phase_arg_of_norm_one (z : ℂ) (hz : ‖z‖ = 1) : phase z.arg = z := by
  simpa [phase,hz,mul_comm] using Complex.norm_mul_exp_arg_mul_I z

/-- Every physical vector unbiased to Ket has a phase representative on the FULL closed torus. -/
theorem flat_vector_phase_representation (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : ∀ i, Complex.normSq (ψ i) = (1 : ℝ)/6) :
    ∃ θ : Fin 5 → ℝ, ∃ c : ℂ,
      (∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) ∧ Complex.normSq c = 1 ∧
      ψ = fun i => c * unitVector θ i := by
  let q : ℂ := (sixthAmplitude : ℂ)
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast sixthAmplitude_pos.ne'
  have hqn : Complex.normSq q = (1 : ℝ)/6 := by
    simp only [q,Complex.normSq_ofReal,← pow_two,sixthAmplitude_sq]
  let u : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) := fun i => ψ i / q
  have hu (i : Fin 6) : Complex.normSq (u i) = 1 := by
    dsimp [u]
    rw [Complex.normSq_div,hψ,hqn]
    norm_num
  let c : ℂ := u 0
  let z : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) := fun i => (starRingEnd ℂ) c * u i
  have hc : Complex.normSq c = 1 := hu 0
  have hz0 : z 0 = 1 := by
    change (starRingEnd ℂ) c * c = 1
    rw [← Complex.normSq_eq_conj_mul_self,hc]
    norm_num
  have hz (i : Fin 6) : ‖z i‖ = 1 := by
    have hn : Complex.normSq (z i) = 1 := by
      dsimp [z]
      rw [Complex.normSq_mul,Complex.normSq_conj,hc,hu,mul_one]
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg (z i)]
  let θ : Fin 5 → ℝ := fun j => (z j.succ).arg
  have he : phaseVector θ = z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz0.symm
    · exact phase_arg_of_norm_one (z j.succ) (hz j.succ)
  refine ⟨θ,c,(fun j => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩),hc,?_⟩
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [mul_comm,← Complex.normSq_eq_conj_mul_self,hc]
    norm_num
  funext i
  change ψ i = c * (q * phaseVector θ i)
  rw [he]
  calc
    ψ i = q * u i := by dsimp [u]; field_simp
    _ = c * (q * z i) := by dsimp [z]; rw [← mul_assoc]; rw [mul_comm c q]; rw [mul_assoc q,← mul_assoc c,hcc,one_mul]

end QuantumAlgorithm.MUB6Phase.Exact

namespace QuantumAlgorithm.MUB6Phase.Exact
open MUB

def PhaseSolution (H : MatrixSix) (θ : Fin 5 → ℝ) : Prop :=
  ∀ j, Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) (phaseVector θ)) = 6

def CommonCandidate (H : MatrixSix) (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) : Prop :=
  (∀ i, Complex.normSq (ψ i) = (1 : ℝ)/6) ∧
  ∀ j, Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => normalizeHadamard H i j) ψ) = (1 : ℝ)/6

/-- Both normalizations and the free global phase are accounted for exactly. -/
theorem common_candidate_phase_solution (H : MatrixSix) (θ : Fin 5 → ℝ) (c : ℂ)
    (hc : Complex.normSq c = 1)
    (hm : ∀ j, Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => normalizeHadamard H i j)
      (fun i => c * unitVector θ i)) = (1 : ℝ)/6) : PhaseSolution H θ := by
  intro j
  have he := inner_rephase (sixthAmplitude : ℂ) (c * (sixthAmplitude : ℂ))
    (fun i => H i j) (phaseVector θ)
  have hj := hm j
  have hid : (fun i => c * unitVector θ i) =
      (fun i => (c * (sixthAmplitude : ℂ)) * phaseVector θ i) := by
    funext i
    exact (mul_assoc _ _ _).symm
  rw [hid] at hj
  change Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (sixthAmplitude : ℂ) * H i j)
    (fun i => (c * (sixthAmplitude : ℂ)) * phaseVector θ i)) = (1 : ℝ)/6 at hj
  rw [he,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_conj,hc,Complex.normSq_ofReal,← pow_two,sixthAmplitude_sq] at hj
  linarith

/-- A source coverage proof on the full closed torus excludes every candidate basis. -/
theorem no_candidate_basis_of_phase_cover (H : MatrixSix)
    (cover : ∀ θ : Fin 5 → ℝ, (∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) →
      PhaseSolution H θ → ∃ a : Fin 48, InLargeDomain a θ)
    (B : Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : ∀ j, CommonCandidate H (B j)) :
    ¬ OrthonormalColumns B := by
  apply no_basis_of_large_domain_cover (CommonCandidate H) ?_ B hB
  intro ψ hψ
  obtain ⟨θ,c,hθ,hc,he⟩ := flat_vector_phase_representation ψ hψ.1
  have hs : PhaseSolution H θ := by
    apply common_candidate_phase_solution H θ c hc
    intro j
    rw [← he]
    exact hψ.2 j
  obtain ⟨a,ha⟩ := cover θ hθ hs
  exact ⟨a,θ,c,ha,hc,he⟩

end QuantumAlgorithm.MUB6Phase.Exact

namespace QuantumAlgorithm.MUB6Phase.Exact
open MUB

/-- Coverage for one actual source matrix forbids a quartet containing its Ket/source pair.
The source coverage premise is visible; no universal-H coverage is asserted. -/
theorem no_four_with_source_of_phase_cover (H : MatrixSix)
    (cover : ∀ θ : Fin 5 → ℝ, (∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) →
      PhaseSolution H θ → ∃ a : Fin 48, InLargeDomain a θ)
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (h0 : ∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j)
    (h1 : ∀ j, B 1 j = fun i => normalizeHadamard H i j) : ¬ IsFamily B := by
  intro hB
  apply no_candidate_basis_of_phase_cover H cover (B 2) ?_ (hB.1 2)
  intro j
  constructor
  · intro i
    exact coordinate_normSq_of_ket_basis B hB 0 2 h0 (by decide) i j
  · intro k
    have h := hB.2 1 2 (by decide) k j
    rw [h1] at h
    exact h

end QuantumAlgorithm.MUB6Phase.Exact
