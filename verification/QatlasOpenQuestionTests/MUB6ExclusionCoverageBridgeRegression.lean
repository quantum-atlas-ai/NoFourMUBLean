import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ExclusionCoverageBridge
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Strict literal-type regression and nonvacuous specialization consumers for
`MUB6ExclusionCoverageBridge`. -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6ExclusionCoverageBridgeRegression

section LiteralTypeBindings

example : ∀ (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6),
    ‖A i j‖ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A :=
  entry_norm_le_frobenius_six

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (i j : Fin 6), ‖H i j - H0 i j‖ ≤ r_H :=
  entry_sub_norm_le_of_frobenius_le

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
    (∀ i j, Complex.normSq (H i j) = 1) →
    ∀ (i j : Fin 6), ‖H i j‖ ≤ 1 :=
  flat_entry_norm_le_one

example : ∀ (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6),
    (∑ i : Fin 6, Complex.normSq (A i j)) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A ^ 2 :=
  column_normSq_le_frobenius_sq

example : ∀ (x y : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y) ≤
      (∑ i : Fin 6, Complex.normSq (x i)) *
        (∑ i : Fin 6, Complex.normSq (y i)) :=
  normSq_inner_le

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (H - H0) i j) v :=
  inner_column_sub

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ^ 2 *
        (∑ i : Fin 6, Complex.normSq (v i)) :=
  inner_column_diff_normSq_le

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      (∀ i, Complex.normSq (v i) = 1) →
      ∀ (j : Fin 6),
        ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ ≤ Real.sqrt 6 * r_H :=
  unnormalized_column_overlap_diff_bound

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      (∀ i, Complex.normSq (v i) = 1) →
      ∀ (j : Fin 6),
        Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v) = 6 →
        |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ - Real.sqrt 6| ≤
            Real.sqrt 6 * r_H ∧
          |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) - 6| ≤
            6 * r_H * (2 + r_H) :=
  unnormalized_overlap_perturbation_bridge

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (θ : Fin 5 → ℝ),
      QuantumAlgorithm.MUB6Phase.Exact.PhaseSolution H θ →
      ∀ (j : Fin 5),
        |QuantumAlgorithm.MUB6Root.residual H0 θ j| ≤ 6 * r_H * (2 + r_H) :=
  phaseSolution_center_residual_bound

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H ψ →
      CenterPerturbedCandidate H0 r_H ψ :=
  commonCandidate_imp_centerPerturbedCandidate

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    let H := dephasedFourBasisHadamard b
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (H i j) = 1) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
      (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
      (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
      (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
          (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) :=
  four_basis_dephased_same_input_bridge

example : ∀ (b : Fin 4 → Basis6)
    (A : QuantumAlgorithm.MUB6Root.QSource) (eta : ℚ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - QuantumAlgorithm.MUB6Root.sourceCast A) ≤ (eta : ℝ) →
    ∀ (c : QuantumAlgorithm.MUB6Root.CoverTree 5 48),
      QuantumAlgorithm.MUB6Root.coverCheck
        QuantumAlgorithm.MUB6Root.phaseTarget
        (QuantumAlgorithm.MUB6Root.polynomialBoundsCheck A eta)
        QuantumAlgorithm.MUB6Root.phaseRoot c = true →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_frobenius_polynomial_cover

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ),
    (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
    ∀ (O U : ι → ι → Prop),
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U →
      (∀ a c ψ φ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
        QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c) →
      (∀ a c ψ φ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
        Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
      (∀ ψ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_dephased_ball_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dephasedFourBasisHadamard b - H0) ≤ r_H →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ),
      (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
          Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) →
        ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_center_ball_graphs

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      let H := dephasedFourBasisHadamard b
      (∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        SignedSeed.vertex b_sign ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison (SignedSeed.vertex b_sign)) < 1 / 4) ∧
      (∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
        (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
        (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
            (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) :=
  signed_seed_eight_center_same_input_bridge

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      let H := dephasedFourBasisHadamard b
      ∃ b_sign : Fin 2 → Fin 2 → Bool, ∃ φ : Fin 6 → Fin 6 → ℝ,
        SignedSeed.goodSigns b_sign = true ∧
        SignedSeed.vertex b_sign ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        ((SignedSeed.fullCenter b_sign)ᴴ * SignedSeed.fullCenter b_sign =
          (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
          SignedSeed.fullCenter b_sign * (SignedSeed.fullCenter b_sign)ᴴ =
            (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
          ∀ i j, Complex.normSq (SignedSeed.fullCenter b_sign i j) = 1) ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (H - SignedSeed.fullCenter b_sign) ^ 2 < 663169 / 26214400 ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - SignedSeed.fullCenter b_sign) < 1 / 6 ∧
        (∀ i j, |φ i j| ≤ 1 / 6) ∧
        (∀ i j, H i j = SignedSeed.fullCenter b_sign i j *
          Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) ∧
        Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
        Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 ∧
        ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
          (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
          (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) ∧
            CenterPerturbedCandidate (SignedSeed.fullCenter b_sign) (1 / 6)
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) :=
  signed_seed_full_matrix_same_input_bridge

example : ∀ (σ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    (∀ i, Complex.normSq (ψ i) = (1 : ℝ) / 6) →
    ∀ (i : Fin 6), Complex.normSq (permuteState σ ψ i) = (1 : ℝ) / 6 :=
  permuteState_flat

example : ∀ (σ : Equiv.Perm (Fin 6))
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (permuteState σ ψ) (permuteState σ φ) =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ :=
  inner_permuteState

example : ∀ {k : ℕ} (σ : Equiv.Perm (Fin 6))
    (B : Fin k → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B →
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily (fun r j => permuteState σ (B r j)) :=
  isFamily_permuteState

example : ∀ (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    permuteState σ (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ v) :=
  permuteState_cycleVector

example : ∀ (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v s ψ →
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (permutePhase6 σ v) s (permuteState σ ψ) :=
  inBall_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (j : Fin 6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => M i (τ j)) (permuteState σ ψ) :=
  inner_submatrix_column_eq_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (j : Fin 6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard M i (τ j))
        (permuteState σ ψ) :=
  inner_normalizeHadamard_submatrix_eq_permuteState

example : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (M.submatrix σ τ) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M :=
  spectralFrobenius_submatrix_equiv

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (M.submatrix σ τ) ψ →
    QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate M (permuteState σ ψ) :=
  commonCandidate_submatrix_imp_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    CenterPerturbedCandidate (M.submatrix σ τ) r_H ψ →
    CenterPerturbedCandidate M r_H (permuteState σ ψ) :=
  centerPerturbedCandidate_submatrix_imp_permuteState

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    SignedSeed.fullCenter b =
      SignedSeed.canonicalCenter.submatrix
        (SignedSeed.centerRowPerm b) (SignedSeed.centerColPerm b) :=
  fullCenter_eq_submatrix_canonicalCenter

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (r_H : ℝ) (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ →
      CenterPerturbedCandidate SignedSeed.canonicalCenter r_H
        (permuteState (SignedSeed.centerRowPerm b) ψ) :=
  centerPerturbedCandidate_fullCenter_imp_canonicalCenter

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - H0.submatrix σ τ) ≤ r_H →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ),
      (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
          Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) →
        ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_submatrix_center_ball_graphs

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      let H := dephasedFourBasisHadamard b
      ∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        SignedSeed.fullCenter b_sign =
          SignedSeed.canonicalCenter.submatrix
            (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign) ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (H - SignedSeed.canonicalCenter.submatrix
            (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign)) < 1 / 6 ∧
        ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) :=
  signed_seed_canonical_center_same_input_bridge

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s_ball c) φ →
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ →
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s_ball c) φ →
          Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
        ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_canonical_ball_graphs

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6),
    permutePhase6 (SignedSeed.centerRowPerm b)
      (fun i => SignedSeed.fullCenterCyclePhase b i ((SignedSeed.centerColPerm b).symm j)) =
      fun i => SignedSeed.canonicalCyclePhase i j :=
  permutePhase6_fullCenterCyclePhase

example : ∀ (b : Fin 2 → Fin 2 → Bool) (r_φ : ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.fullCenterCyclePhase b i ((SignedSeed.centerColPerm b).symm j)) r_φ
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i ((SignedSeed.centerColPerm b).symm j)) →
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.canonicalCyclePhase i j) r_φ
      (permuteState (SignedSeed.centerRowPerm b)
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i ((SignedSeed.centerColPerm b).symm j))) :=
  inBall_fullCenterCyclePhase_imp_canonicalCyclePhase

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
    (∀ i j, Complex.normSq (H i j) = 1) →
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
    completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
    ∃ b : Fin 2 → Fin 2 → Bool, SignedSeed.goodSigns b = true ∧
      ∀ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
          (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36)
          (permuteState (SignedSeed.centerRowPerm b)
            (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i
              ((SignedSeed.centerColPerm b).symm j))) :=
  actual_source_permuted_columns_in_canonical_cycle_ball

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      ∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
          (∀ j : Fin 6,
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
              (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36)
              (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) :=
  four_basis_signed_seed_canonical_cycle_ball_bridge

example : ∀ (u w : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector u)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector w) =
      (1 / 6 : ℂ) * ∑ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (w j - u j)) :=
  cycle_inner_two_centers

example : ∀ (x : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ℝ),
    0 ≤ s → (∑ j : Fin 6, x j ^ 2) ≤ s ^ 2 →
    (∑ j : Fin 6, |x j|) ≤ Real.sqrt 6 * s :=
  phase6_l1_le_sqrt6_mul

example : ∀ (va vc xa xc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ),
    0 ≤ sa → 0 ≤ sc →
    (∑ j : Fin 6, xa j ^ 2) ≤ sa ^ 2 →
    (∑ j : Fin 6, xc j ^ 2) ≤ sc ^ 2 →
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (va + xa))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (vc + xc)) -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ ≤
      (2 * Real.pi / Real.sqrt 6) * (sa + sc) :=
  cycleVector_inner_perturbation_le

example : ∀ (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ),
    0 ≤ sa → 0 ≤ sc →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ →
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ‖ -
        ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖| ≤
        (2 * Real.pi / Real.sqrt 6) * (sa + sc) :=
  inBall_pair_inner_norm_diff_le

example : ∀ (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ),
    0 ≤ sa → 0 ≤ sc →
    (2 * Real.pi / Real.sqrt 6) * (sa + sc) <
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ ≠ 0 :=
  inBall_pair_inner_ne_zero

example : ∀ (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ),
    0 ≤ sa → 0 ≤ sc →
    (2 * Real.pi / Real.sqrt 6) * (sa + sc) <
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 :=
  inBall_pair_inner_normSq_ne_one_div_six

example : ∀ (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) = 1 :=
  cycleVector_inner_self

example : (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) <
    1 - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude :=
  pair_ball_overlap_budget_at_one_div_36

example : ∀ (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v (1 / 36) ψ →
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v (1 / 36) φ →
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ ≠ 0 ∧
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 :=
  inBall_one_div_36_same_center_ne_zero_and_ne_one_div_six

example : ∀ (j : Fin 6),
    (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard SignedSeed.canonicalCenter i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (fun i => SignedSeed.canonicalCyclePhase i j) :=
  normalizeHadamard_canonicalCenter_eq_cycleVector

example : ∀ (j k : Fin 6), j ≠ k →
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => SignedSeed.canonicalCyclePhase i j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => SignedSeed.canonicalCyclePhase i k)) =
      0 :=
  canonicalCyclePhase_column_inner_eq_zero

example : (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) <
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude :=
  pair_ball_overlap_budget_lt_sixthAmplitude_at_one_div_36

example : ∀ (j k : Fin 6), j ≠ k →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
        (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
        (fun i => SignedSeed.canonicalCyclePhase i k) (1 / 36) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 :=
  inBall_one_div_36_distinct_canonical_columns_normSq_ne_one_div_six

example : ∀ {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (a c : ι),
    0 ≤ s a → 0 ≤ s c →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 →
      ballPairOrthogonalGraph v s a c :=
  ballPairOrthogonalGraph_sound

example : ∀ {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (a c : ι),
    0 ≤ s a → 0 ≤ s c →
    ∀ (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 →
      ballPairUnbiasedGraph v s a c :=
  ballPairUnbiasedGraph_sound

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dephasedFourBasisHadamard b - H0) ≤ r_H →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ),
      (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph v s) (ballPairUnbiasedGraph v s) →
      (∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_analytic_center_ball_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph v s_ball) (ballPairUnbiasedGraph v s_ball) →
      (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs

example : ∀ (j k : Fin 6),
    ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius j k ↔ j ≠ k :=
  ballPairOrthogonalGraph_canonicalColumnPhase_iff

example : ∀ (j k : Fin 6),
    ¬ ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k :=
  not_ballPairUnbiasedGraph_canonicalColumnPhase

example :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius)
      (ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius) :=
  not_twoSixPattern_canonicalColumnPhase

noncomputable example : (Fin 2 → Fin 2 → Bool) → Fin 6 → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
  fullCenterColumnPhase

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6),
    permutePhase6 (SignedSeed.centerRowPerm b) (fullCenterColumnPhase b j) =
      canonicalColumnPhase (SignedSeed.centerColPerm b j) :=
  permutePhase6_fullCenterColumnPhase

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b k)) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b j)))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b k))) :=
  cycleVector_fullCenterColumnPhase_inner_eq

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6),
    ballPairOrthogonalGraph (fullCenterColumnPhase b) canonicalColumnRadius j k ↔ j ≠ k :=
  ballPairOrthogonalGraph_fullCenterColumnPhase_iff

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6),
    ¬ ballPairUnbiasedGraph (fullCenterColumnPhase b) canonicalColumnRadius j k :=
  not_ballPairUnbiasedGraph_fullCenterColumnPhase

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph (fullCenterColumnPhase b) canonicalColumnRadius)
      (ballPairUnbiasedGraph (fullCenterColumnPhase b) canonicalColumnRadius) :=
  not_twoSixPattern_fullCenterColumnPhase

example : ∀ (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v 0
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) :=
  cycleVector_mem_inBall_zero

example : ∀ (r_H : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    0 ≤ sc →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate SignedSeed.canonicalCenter r_H ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
      ∀ (j : Fin 6),
        |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
            (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
            (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
            (2 * Real.pi / Real.sqrt 6) * sc :=
  centerPerturbedCandidate_inBall_center_overlap_bound

example : ∀ (j : Fin 6) (s_col : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    0 ≤ s_col → 0 ≤ sc →
    ∀ (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase j) s_col col_j →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6 →
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
        (2 * Real.pi / Real.sqrt 6) * (s_col + sc) :=
  canonical_column_ball_candidate_center_overlap_bound

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (r_H : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
      0 ≤ sc →
      ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
        CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
        ∀ (j : Fin 6),
          |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
              (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
              (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
            QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
            QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
              (2 * Real.pi / Real.sqrt 6) * sc :=
  fullCenter_perturbedCandidate_inBall_center_overlap_bound

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6) (s_col : ℝ)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    0 ≤ s_col → 0 ≤ sc →
    ∀ (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b j) s_col col_j →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6 →
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
        (2 * Real.pi / Real.sqrt 6) * (s_col + sc) :=
  fullCenter_column_ball_candidate_center_overlap_bound

example : ∀ (b : Fin 4 → Basis6),
    BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      ∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
          (∀ j : Fin 6,
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
              (canonicalColumnPhase j) (1 / 36)
              (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) ∧
            ∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
              0 ≤ sc →
              QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
                (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
              ∀ j : Fin 6,
                |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                  QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                  (2 * Real.pi / Real.sqrt 6) * (1 / 36 + sc) ∧
                |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                  QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                  QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6) +
                    (2 * Real.pi / Real.sqrt 6) * sc) :=
  four_basis_signed_seed_canonical_column_candidate_overlap_bound

example : Fin 6 → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 → ℝ → Prop :=
  canonicalColumnCandidateUCompatible

example : ∀ (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) {sc sc' : ℝ},
    sc ≤ sc' →
    canonicalColumnCandidateUCompatible j vc sc →
    canonicalColumnCandidateUCompatible j vc sc' :=
  canonicalColumnCandidateUCompatible_mono

example : ∀ (j k : Fin 6),
    canonicalColumnCandidateUCompatible j (canonicalColumnPhase k) (1 / 36) ↔
      ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k :=
  canonicalColumnCandidateUCompatible_canonicalColumnPhase_iff

example : ∀ (j k : Fin 6) {sc : ℝ},
    sc ≤ 1 / 36 →
    ¬ canonicalColumnCandidateUCompatible j (canonicalColumnPhase k) sc :=
  not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le

example : ∀ (b : Fin 4 → Basis6),
    BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      ∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
          (∀ j : Fin 6,
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
              (canonicalColumnPhase j) (1 / 36)
              (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
              0 ≤ sc →
              QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
                (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
              ∀ j : Fin 6, canonicalColumnCandidateUCompatible j vc sc) ∧
            (∀ (k : Fin 6) (sc : ℝ),
              0 ≤ sc → sc ≤ 1 / 36 →
              ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase k) sc
                (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) :=
  four_basis_signed_seed_canonical_column_u_compatible

example : (Fin 2 → Fin 2 → Bool) → Fin 6 → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 → ℝ → Prop :=
  fullCenterColumnCandidateUCompatible

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) {sc sc' : ℝ},
    sc ≤ sc' →
    fullCenterColumnCandidateUCompatible b j vc sc →
    fullCenterColumnCandidateUCompatible b j vc sc' :=
  fullCenterColumnCandidateUCompatible_mono

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b j)))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (permutePhase6 (SignedSeed.centerRowPerm b) vc)) :=
  cycleVector_fullCenterColumnPhase_candidate_inner_eq

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    fullCenterColumnCandidateUCompatible b j vc sc ↔
      canonicalColumnCandidateUCompatible
        (SignedSeed.centerColPerm b j)
        (permutePhase6 (SignedSeed.centerRowPerm b) vc) sc :=
  fullCenterColumnCandidateUCompatible_permutePhase6_iff

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6),
    fullCenterColumnCandidateUCompatible b j (fullCenterColumnPhase b k) (1 / 36) ↔
      ballPairUnbiasedGraph (fullCenterColumnPhase b) (fun _ => 1 / 36) j k :=
  fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_iff

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) {sc : ℝ},
    sc ≤ 1 / 36 →
    ¬ fullCenterColumnCandidateUCompatible b j (fullCenterColumnPhase b k) sc :=
  not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le

example : ∀ (b : Fin 4 → Basis6),
    BasisMUBFamily b →
    ∀ (s : Fin 9 → ℝ),
      (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
        (fun j : Fin 4 => SignedSeed.signs j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
        (fun i : Fin 4 => SignedSeed.signs i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      ∃ b_sign : Fin 2 → Fin 2 → Bool,
        SignedSeed.goodSigns b_sign = true ∧
        ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
          QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
          (∀ j : Fin 6, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
          (∀ j : Fin 6,
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
              (fullCenterColumnPhase b_sign j) (1 / 36) (B 1 j)) ∧
          (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
            (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
              0 ≤ sc →
              QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
                (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
              ∀ j : Fin 6, fullCenterColumnCandidateUCompatible b_sign j vc sc) ∧
            (∀ (k : Fin 6) (sc : ℝ),
              0 ≤ sc → sc ≤ 1 / 36 →
              ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b_sign k) sc
                (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) :=
  four_basis_signed_seed_fullCenter_column_u_compatible

example : ℝ → Fin 6 → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 → ℝ → Prop :=
  canonicalFrobeniusCandidateCompatible

example :
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6 : ℝ) <
      (2 * Real.pi / Real.sqrt 6) * (1 / 36 : ℝ) :=
  frobenius_one_div_six_lt_column_ball_one_div_36

example : ∀ (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc →
    canonicalColumnCandidateUCompatible j vc sc :=
  canonicalFrobeniusCandidateCompatible_imp_uCompatible

example : ∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    0 ≤ sc →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
      ∀ (j : Fin 6),
        canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc ∧
          canonicalColumnCandidateUCompatible j vc sc :=
  centerPerturbedCandidate_inBall_imp_uCompatible

example : ∀ (k : Fin 6) {sc : ℝ},
    0 ≤ sc → sc ≤ 1 / 36 →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase k) sc ψ :=
  centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le

example : ∀ {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    CanonicalUCompatibleIndex v s_ball =
      {a : ι // ∀ j : Fin 6, canonicalColumnCandidateUCompatible j (v a) (s_ball a)} :=
  fun _ _ => rfl

example : ∀ {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    (∀ a, 0 ≤ s_ball a) →
    (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a' : CanonicalUCompatibleIndex v s_ball,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ :=
  centerPerturbedCandidate_cover_pruned_uCompatible

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : CanonicalUCompatibleIndex v s_ball => v a'.1)
          (fun a' : CanonicalUCompatibleIndex v s_ball => s_ball a'.1))
        (ballPairUnbiasedGraph
          (fun a' : CanonicalUCompatibleIndex v s_ball => v a'.1)
          (fun a' : CanonicalUCompatibleIndex v s_ball => s_ball a'.1)) →
      (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_pruned_ball_graphs

example : ∀ {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    CanonicalFrobeniusCompatibleIndex v s_ball =
      {a : ι // ∀ j : Fin 6, canonicalFrobeniusCandidateCompatible (1 / 6) j (v a) (s_ball a)} :=
  fun _ _ => rfl

example : ∀ {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    CanonicalFrobeniusCompatibleIndex v s_ball →
    CanonicalUCompatibleIndex v s_ball :=
  canonicalFrobeniusCompatibleIndex_to_uCompatible

example : ∀ {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    Function.Injective (canonicalFrobeniusCompatibleIndex_to_uCompatible v s_ball) :=
  canonicalFrobeniusCompatibleIndex_to_uCompatible_injective

example : ∀ {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    (∀ a, 0 ≤ s_ball a) →
    (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
    ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a' : CanonicalFrobeniusCompatibleIndex v s_ball,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ :=
  centerPerturbedCandidate_cover_pruned_frobeniusCompatible

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => v a'.1)
          (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => s_ball a'.1))
        (ballPairUnbiasedGraph
          (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => v a'.1)
          (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => s_ball a'.1)) →
      (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs

example : (Fin 2 → Fin 2 → Bool) → ℝ → Fin 6 → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 → ℝ → Prop :=
  fullCenterFrobeniusCandidateCompatible

example : ∀ (b : Fin 2 → Fin 2 → Bool) (r_H : ℝ) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    fullCenterFrobeniusCandidateCompatible b r_H j vc sc ↔
      canonicalFrobeniusCandidateCompatible r_H
        (SignedSeed.centerColPerm b j)
        (permutePhase6 (SignedSeed.centerRowPerm b) vc) sc :=
  fullCenterFrobeniusCandidateCompatible_permutePhase6_iff

example : ∀ (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
    fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc →
    fullCenterColumnCandidateUCompatible b j vc sc :=
  fullCenterFrobeniusCandidateCompatible_imp_uCompatible

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
      0 ≤ sc →
      ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
        CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ →
        ∀ (j : Fin 6),
          fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc ∧
            fullCenterColumnCandidateUCompatible b j vc sc :=
  fullCenter_perturbedCandidate_inBall_imp_uCompatible

example : ∀ (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (k : Fin 6) {sc : ℝ},
      0 ≤ sc → sc ≤ 1 / 36 →
      ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
        CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b k) sc ψ :=
  fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterUCompatibleIndex b v s_ball =
      {a : ι // ∀ j : Fin 6, fullCenterColumnCandidateUCompatible b j (v a) (s_ball a)} :=
  fun _ _ _ => rfl

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterFrobeniusCompatibleIndex b v s_ball =
      {a : ι // ∀ j : Fin 6, fullCenterFrobeniusCandidateCompatible b (1 / 6) j (v a) (s_ball a)} :=
  fun _ _ _ => rfl

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterFrobeniusCompatibleIndex b v s_ball →
    FullCenterUCompatibleIndex b v s_ball :=
  fullCenterFrobeniusCompatibleIndex_to_uCompatible

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    Function.Injective (fullCenterFrobeniusCompatibleIndex_to_uCompatible b v s_ball) :=
  fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterUCompatibleIndex b v s_ball →
    CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  fullCenterUCompatibleIndex_to_canonical

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball →
    FullCenterUCompatibleIndex b v s_ball :=
  canonicalUCompatibleIndex_to_fullCenter

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterUCompatibleIndex b v s_ball),
    canonicalUCompatibleIndex_to_fullCenter b v s_ball
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a') = a' :=
  fullCenterUCompatibleIndex_to_canonical_left_inv

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterFrobeniusCompatibleIndex b v s_ball →
    CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  fullCenterFrobeniusCompatibleIndex_to_canonical

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball →
    FullCenterFrobeniusCompatibleIndex b v s_ball :=
  canonicalFrobeniusCompatibleIndex_to_fullCenter

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterFrobeniusCompatibleIndex b v s_ball),
    canonicalFrobeniusCompatibleIndex_to_fullCenter b v s_ball
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a') = a' :=
  fullCenterFrobeniusCompatibleIndex_to_canonical_left_inv

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
        CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        ∃ a' : FullCenterUCompatibleIndex b v s_ball,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ :=
  fullCenter_perturbedCandidate_cover_pruned_uCompatible

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ∀ (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)),
        CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
        ∃ a' : FullCenterFrobeniusCompatibleIndex b v s_ball,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ :=
  fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball),
    fullCenterUCompatibleIndex_to_canonical b v s_ball
      (canonicalUCompatibleIndex_to_fullCenter b v s_ball a') = a' :=
  fullCenterUCompatibleIndex_to_canonical_right_inv

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball),
    fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball
      (canonicalFrobeniusCompatibleIndex_to_fullCenter b v s_ball a') = a' :=
  fullCenterFrobeniusCompatibleIndex_to_canonical_right_inv

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterUCompatibleIndex b v s_ball ≃
      CanonicalUCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  fullCenterUCompatibleIndex_equiv_canonical

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    FullCenterFrobeniusCompatibleIndex b v s_ball ≃
      CanonicalFrobeniusCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  fullCenterFrobeniusCompatibleIndex_equiv_canonical

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b0 = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6 →
      (∀ a, 0 ≤ s_ball a) →
      (∀ a' : FullCenterUCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterUCompatibleIndex b0 v s_ball => v a'.1)
          (fun a' : FullCenterUCompatibleIndex b0 v s_ball => s_ball a'.1))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterUCompatibleIndex b0 v s_ball => v a'.1)
          (fun a' : FullCenterUCompatibleIndex b0 v s_ball => s_ball a'.1)) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_pruned_ball_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b0 = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6 →
      (∀ a, 0 ≤ s_ball a) →
      (∀ a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => v a'.1)
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => s_ball a'.1))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => v a'.1)
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => s_ball a'.1)) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs

example : ∀ (σ : Equiv.Perm (Fin 6))
    (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ va))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ vc)) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc) :=
  cycleVector_permutePhase6_inner_eq

example : ∀ {ι : Type*} (σ : Equiv.Perm (Fin 6))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι),
    ballPairOrthogonalGraph (fun i => permutePhase6 σ (v i)) s a c ↔
      ballPairOrthogonalGraph v s a c :=
  ballPairOrthogonalGraph_permutePhase6_iff

example : ∀ {ι : Type*} (σ : Equiv.Perm (Fin 6))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι),
    ballPairUnbiasedGraph (fun i => permutePhase6 σ (v i)) s a c ↔
      ballPairUnbiasedGraph v s a c :=
  ballPairUnbiasedGraph_permutePhase6_iff

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterUCompatibleIndex b v s_ball),
    ballPairOrthogonalGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairOrthogonalGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c :=
  ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterUCompatibleIndex b v s_ball),
    ballPairUnbiasedGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairUnbiasedGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c :=
  ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterFrobeniusCompatibleIndex b v s_ball),
    ballPairOrthogonalGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairOrthogonalGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c :=
  ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterFrobeniusCompatibleIndex b v s_ball),
    ballPairUnbiasedGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairUnbiasedGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c :=
  ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
      (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ),
      (∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
          (ballPairOrthogonalGraph
            (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
            (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))
          (ballPairUnbiasedGraph
            (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
            (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
      (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ),
      (∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
          (ballPairOrthogonalGraph
            (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
            (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))
          (ballPairUnbiasedGraph
            (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
            (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs

example : ∀ {α β : Type*} (f : α → β),
    Function.Injective f →
    ∀ (Oα Uα : α → α → Prop) (Oβ Uβ : β → β → Prop),
      (∀ a c, Oα a c → Oβ (f a) (f c)) →
      (∀ a c, Uα a c → Uβ (f a) (f c)) →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oα Uα →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oβ Uβ :=
  twoSixPattern_map_of_imp

example : ∀ {α β : Type*} (e : α ≃ β)
    (Oα Uα : α → α → Prop) (Oβ Uβ : β → β → Prop),
    (∀ a c, Oβ (e a) (e c) ↔ Oα a c) →
    (∀ a c, Uβ (e a) (e c) ↔ Uα a c) →
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oβ Uβ ↔
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oα Uα) :=
  twoSixPattern_equiv_iff

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1)) :=
  twoSixPattern_fullCenterUCompatibleIndex_iff_canonical

example : ∀ {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1)) :=
  twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b0 = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6 →
      (∀ a, 0 ≤ s_ball a) →
      (∀ a' : FullCenterUCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
          (fun x => s_ball x.1))
        (ballPairUnbiasedGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
          (fun x => s_ball x.1)) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool),
    SignedSeed.goodSigns b0 = true →
    ∀ (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6 →
      (∀ a, 0 ≤ s_ball a) →
      (∀ a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10) →
      (∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
          (fun x => s_ball x.1))
        (ballPairUnbiasedGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
          (fun x => s_ball x.1)) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
      (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ),
      (∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
          (ballPairOrthogonalGraph
            (fun x : CanonicalUCompatibleIndex
                (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
              permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
            (fun x => s_ball b0 x.1))
          (ballPairUnbiasedGraph
            (fun x : CanonicalUCompatibleIndex
                (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
              permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
            (fun x => s_ball b0 x.1))) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ),
    (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
    completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))) →
    completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))) →
    ∀ (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
      (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ),
      (∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ) →
      (∀ b0, SignedSeed.goodSigns b0 = true →
        ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
          (ballPairOrthogonalGraph
            (fun x : CanonicalFrobeniusCompatibleIndex
                (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
              permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
            (fun x => s_ball b0 x.1))
          (ballPairUnbiasedGraph
            (fun x : CanonicalFrobeniusCompatibleIndex
                (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
              permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
            (fun x => s_ball b0 x.1))) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs

end LiteralTypeBindings

section ConcreteRadiusSpecializations

/-- At Frobenius radius `r_H = 1/6`, the unnormalized squared overlap against `H0`
shifts by at most `13/6` from `6`, hence lies in `[23/6, 49/6]`. -/
example (H H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ (1 / 6 : ℝ))
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hv : ∀ i, Complex.normSq (v i) = 1) (j : Fin 6)
    (hunbiased : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v) = 6) :
    |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) - 6| ≤ (13 / 6 : ℝ) ∧
      (23 / 6 : ℝ) ≤ Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) ∧
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) ≤ (49 / 6 : ℝ) := by
  have h := (unnormalized_overlap_perturbation_bridge H H0 (1 / 6 : ℝ) hFrob v hv j hunbiased).2
  have h13 : (6 : ℝ) * (1 / 6 : ℝ) * (2 + (1 / 6 : ℝ)) = 13 / 6 := by norm_num
  rw [h13] at h
  have habs := abs_le.mp h
  refine ⟨h, by linarith, by linarith⟩

/-- At Frobenius radius `r_H = 1/6`, the normalized squared overlap against `normalizeHadamard H0`
shifts by at most `13/216` from `1/6`, hence lies in `[23/216, 49/216]`. -/
example (H H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ (1 / 6 : ℝ))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H ψ) (j : Fin 6) :
    |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H0 i j) ψ) - (1 : ℝ) / 6| ≤
      (13 / 216 : ℝ) := by
  have h := ((commonCandidate_imp_centerPerturbedCandidate H H0 (1 / 6 : ℝ) hFrob ψ hCan).2 j).2
  norm_num at h ⊢
  exact h

/-- Concrete canonical sign fixture: `fullCenter canonicalSigns` is the identity submatrix
of `canonicalCenter`. -/
example :
    SignedSeed.fullCenter SignedSeed.canonicalSigns =
      SignedSeed.canonicalCenter.submatrix
        (SignedSeed.centerRowPerm SignedSeed.canonicalSigns)
        (SignedSeed.centerColPerm SignedSeed.canonicalSigns) :=
  fullCenter_eq_submatrix_canonicalCenter
    SignedSeed.canonicalSigns SignedSeed.canonicalSigns_good

/-- Every unitary signed center `fullCenter b` has the exact same Frobenius norm as
`canonicalCenter`. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (SignedSeed.fullCenter b) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius SignedSeed.canonicalCenter := by
  rw [fullCenter_eq_submatrix_canonicalCenter b hb]
  exact spectralFrobenius_submatrix_equiv SignedSeed.canonicalCenter
    (SignedSeed.centerRowPerm b) (SignedSeed.centerColPerm b)

/-- Concrete orbit transport at `r_H = 1/6`: any `CenterPerturbedCandidate (fullCenter b) (1/6) ψ`
for a unitary sign vertex `b` maps via `permuteState (centerRowPerm b)` to a state whose
normalized squared overlaps against `canonicalCenter` all lie within `13/216` of `1/6`. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6 : ℝ) ψ)
    (j : Fin 6) :
    |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard SignedSeed.canonicalCenter i j)
        (permuteState (SignedSeed.centerRowPerm b) ψ)) - (1 : ℝ) / 6| ≤
      (13 / 216 : ℝ) := by
  have h := ((centerPerturbedCandidate_fullCenter_imp_canonicalCenter
    b hb (1 / 6 : ℝ) ψ hCan).2 j).2
  norm_num at h ⊢
  exact h

/-- Concrete canonical-center cycle-phase alignment at `canonicalSigns` and column `0`:
permuting `fullCenterCyclePhase canonicalSigns · ((centerColPerm canonicalSigns).symm 0)` by
`centerRowPerm canonicalSigns` yields `canonicalCyclePhase · 0`. -/
example :
    permutePhase6 (SignedSeed.centerRowPerm SignedSeed.canonicalSigns)
      (fun i => SignedSeed.fullCenterCyclePhase SignedSeed.canonicalSigns i
        ((SignedSeed.centerColPerm SignedSeed.canonicalSigns).symm 0)) =
      fun i => SignedSeed.canonicalCyclePhase i 0 :=
  permutePhase6_fullCenterCyclePhase SignedSeed.canonicalSigns 0

/-- Non-vacuous witness at `sa = sc = 1 / 36`: the canonical column cycle vectors
`cycleVector (canonicalCyclePhase · 0)` and `cycleVector (canonicalCyclePhase · 1)` belong to
their respective `1 / 36` cycle balls, `inBall_one_div_36_same_center_ne_zero_and_ne_one_div_six`
rules out both orthogonality (`O`-edge) and mutual unbiasedness (`U`-edge) on column `0`, and
`inBall_one_div_36_distinct_canonical_columns_normSq_ne_one_div_six` rules out mutual
unbiasedness (`U`-edge) between columns `0` and `1`. -/
example :
    let v0 : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
      fun i => SignedSeed.canonicalCyclePhase i 0
    let v1 : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
      fun i => SignedSeed.canonicalCyclePhase i 1
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v0 (1 / 36)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0) ∧
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v1 (1 / 36)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v1) ∧
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0) ≠ 0 ∧
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)) ≠ (1 : ℝ) / 6 ∧
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v1)) ≠ (1 : ℝ) / 6 := by
  intro v0 v1
  have hin0 : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v0 (1 / 36)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0) := by
    refine ⟨0, 1, by simp, by norm_num, Complex.normSq_one, ?_⟩
    funext i
    simp
  have hin1 : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v1 (1 / 36)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v1) := by
    refine ⟨0, 1, by simp, by norm_num, Complex.normSq_one, ?_⟩
    funext i
    simp
  have hsame := inBall_one_div_36_same_center_ne_zero_and_ne_one_div_six v0
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0) hin0 hin0
  have hdist := inBall_one_div_36_distinct_canonical_columns_normSq_ne_one_div_six
    0 1 (by decide)
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v0)
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v1) hin0 hin1
  exact ⟨hin0, hin1, hsame.1, hsame.2, hdist⟩

/-- Concrete classification of the canonical column compatibility graphs at `0` and `1`:
`ballPairOrthogonalGraph` holds on `(0, 1)` and fails on `(0, 0)`, `ballPairUnbiasedGraph`
fails on both `(0, 0)` and `(0, 1)`, and `TwoSixPattern` is excluded across all 6 columns. -/
example :
    ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius 0 1 ∧
    ¬ ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius 0 0 ∧
    ¬ ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius 0 0 ∧
    ¬ ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius 0 1 ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius)
      (ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius) :=
  ⟨(ballPairOrthogonalGraph_canonicalColumnPhase_iff 0 1).mpr (by decide),
    fun h => (ballPairOrthogonalGraph_canonicalColumnPhase_iff 0 0).mp h rfl,
    not_ballPairUnbiasedGraph_canonicalColumnPhase 0 0,
    not_ballPairUnbiasedGraph_canonicalColumnPhase 0 1,
    not_twoSixPattern_canonicalColumnPhase⟩

/-- Concrete signed-center column compatibility graph classification at `SignedSeed.canonicalSigns`
and `SignedSeed.flipCol1 SignedSeed.canonicalSigns`: `O` is `K_6`, `U` is empty, and
`TwoSixPattern` is excluded. -/
example :
    ballPairOrthogonalGraph (fullCenterColumnPhase SignedSeed.canonicalSigns)
      canonicalColumnRadius 0 1 ∧
    ¬ ballPairOrthogonalGraph (fullCenterColumnPhase SignedSeed.canonicalSigns)
      canonicalColumnRadius 0 0 ∧
    ¬ ballPairUnbiasedGraph (fullCenterColumnPhase SignedSeed.canonicalSigns)
      canonicalColumnRadius 0 1 ∧
    ballPairOrthogonalGraph
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns))
      canonicalColumnRadius 4 5 ∧
    ¬ ballPairUnbiasedGraph
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns))
      canonicalColumnRadius 4 5 ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns))
        canonicalColumnRadius)
      (ballPairUnbiasedGraph
        (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns))
        canonicalColumnRadius) :=
  ⟨(ballPairOrthogonalGraph_fullCenterColumnPhase_iff SignedSeed.canonicalSigns 0 1).mpr
      (by decide),
    fun h =>
      (ballPairOrthogonalGraph_fullCenterColumnPhase_iff SignedSeed.canonicalSigns 0 0).mp h rfl,
    not_ballPairUnbiasedGraph_fullCenterColumnPhase SignedSeed.canonicalSigns 0 1,
    (ballPairOrthogonalGraph_fullCenterColumnPhase_iff
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 5).mpr (by decide),
    not_ballPairUnbiasedGraph_fullCenterColumnPhase
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 5,
    not_twoSixPattern_fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns)⟩

/-- Concrete radius-`0` cycle-ball membership for the `0`-th canonical column cycle vector. -/
example :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase 0) 0
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase 0)) :=
  cycleVector_mem_inBall_zero (canonicalColumnPhase 0)

/-- Concrete specialization of `centerPerturbedCandidate_inBall_center_overlap_bound` at
Frobenius radius `r_H = 1 / 6` and Stage C fine cycle radius `sc = 2 / 125 = 0.016`. -/
example (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6 : ℝ) ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) ψ) (j : Fin 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6 : ℝ) +
        (2 * Real.pi / Real.sqrt 6) * (2 / 125 : ℝ) :=
  centerPerturbedCandidate_inBall_center_overlap_bound
    (1 / 6 : ℝ) vc (2 / 125 : ℝ) (by norm_num) ψ hCan hψ j

/-- Concrete specialization of `canonical_column_ball_candidate_center_overlap_bound` at
column cycle radius `s_col = 1 / 36` and Stage C fine cycle radius `sc = 2 / 125 = 0.016`. -/
example (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hcol : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase j) (1 / 36 : ℝ) col_j)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) ψ)
    (hunb : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (2 / 125 : ℝ)) :=
  canonical_column_ball_candidate_center_overlap_bound
    j (1 / 36 : ℝ) vc (2 / 125 : ℝ) (by norm_num) (by norm_num) col_j ψ hcol hψ hunb

/-- Concrete specialization of `fullCenter_perturbedCandidate_inBall_center_overlap_bound` at
`SignedSeed.flipCol1 SignedSeed.canonicalSigns`, Frobenius radius `r_H = 1 / 6`, and Stage C
fine cycle radius `sc = 2 / 125 = 0.016`. -/
example (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate
      (SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) (1 / 6 : ℝ) ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) ψ) (j : Fin 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
          (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6 : ℝ) +
        (2 * Real.pi / Real.sqrt 6) * (2 / 125 : ℝ) :=
  fullCenter_perturbedCandidate_inBall_center_overlap_bound
    (SignedSeed.flipCol1 SignedSeed.canonicalSigns) rfl
    (1 / 6 : ℝ) vc (2 / 125 : ℝ) (by norm_num) ψ hCan hψ j

/-- Concrete specialization of `fullCenter_column_ball_candidate_center_overlap_bound` at
`SignedSeed.flipCol1 SignedSeed.canonicalSigns`, column cycle radius `s_col = 1 / 36`, and
Stage C fine cycle radius `sc = 2 / 125 = 0.016`. -/
example (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hcol : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) j) (1 / 36 : ℝ) col_j)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) ψ)
    (hunb : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
          (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (2 / 125 : ℝ)) :=
  fullCenter_column_ball_candidate_center_overlap_bound
    (SignedSeed.flipCol1 SignedSeed.canonicalSigns) j (1 / 36 : ℝ) vc (2 / 125 : ℝ)
    (by norm_num) (by norm_num) col_j ψ hcol hψ hunb

/-- Concrete specialization of `four_basis_signed_seed_canonical_column_candidate_overlap_bound`
instantiated at Stage C fine cycle radius `sc = 2 / 125 = 0.016`. -/
example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          ∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6,
              |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                (2 * Real.pi / Real.sqrt 6) * (1 / 36 + (2 / 125 : ℝ)) ∧
              |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6) +
                  (2 * Real.pi / Real.sqrt 6) * (2 / 125 : ℝ)) := by
  obtain ⟨b_sign, hgood, B_can, hFam, _hColBall, hCan⟩ :=
    four_basis_signed_seed_canonical_column_candidate_overlap_bound b hb s hEnergy hE hB hC
  exact ⟨b_sign, hgood, B_can, hFam, fun p vc hψ j =>
    (hCan p).2 vc (2 / 125 : ℝ) (by norm_num) hψ j⟩

/-- Concrete non-vacuous specializations of
`not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le` at `(0, 0)` (`sc = 1 / 36`),
`(0, 1)` (`sc = 0`), and `(0, 1)` (`sc = 2 / 125 = 0.016`). -/
example :
    ¬ canonicalColumnCandidateUCompatible 0 (canonicalColumnPhase 0) (1 / 36 : ℝ) ∧
    ¬ canonicalColumnCandidateUCompatible 0 (canonicalColumnPhase 1) (0 : ℝ) ∧
    ¬ canonicalColumnCandidateUCompatible 0 (canonicalColumnPhase 1) (2 / 125 : ℝ) :=
  ⟨not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le 0 0 (le_refl (1 / 36)),
    not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le 0 1
      (by norm_num : (0 : ℝ) ≤ 1 / 36),
    not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le 0 1
      (by norm_num : (2 / 125 : ℝ) ≤ 1 / 36)⟩

/-- Concrete specialization of `four_basis_signed_seed_canonical_column_u_compatible` at
Stage C fine cycle radius `sc = 2 / 125 = 0.016` and canonical column radius `1 / 36`. -/
example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6, canonicalColumnCandidateUCompatible j vc (2 / 125 : ℝ)) ∧
          (∀ k : Fin 6,
            ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase k) (1 / 36 : ℝ)
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) := by
  obtain ⟨b_sign, hgood, B_can, hFam, _hColBall, hU⟩ :=
    four_basis_signed_seed_canonical_column_u_compatible b hb s hEnergy hE hB hC
  exact ⟨b_sign, hgood, B_can, hFam, fun p =>
    ⟨fun vc hψ j => (hU p).1 vc (2 / 125 : ℝ) (by norm_num) hψ j,
      fun k => (hU p).2 k (1 / 36 : ℝ) (by norm_num) (le_refl (1 / 36))⟩⟩

/-- Concrete specialization of `cycleVector_fullCenterColumnPhase_candidate_inner_eq` and
`fullCenterColumnCandidateUCompatible_permutePhase6_iff` at
`SignedSeed.flipCol1 SignedSeed.canonicalSigns`, column `4`, and Stage C fine cycle radius
`sc = 2 / 125 = 0.016`. -/
example (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    let b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b0 4))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b0 4)))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (permutePhase6 (SignedSeed.centerRowPerm b0) vc)) ∧
    (fullCenterColumnCandidateUCompatible b0 4 vc (2 / 125 : ℝ) ↔
      canonicalColumnCandidateUCompatible
        (SignedSeed.centerColPerm b0 4)
        (permutePhase6 (SignedSeed.centerRowPerm b0) vc) (2 / 125 : ℝ)) :=
  ⟨cycleVector_fullCenterColumnPhase_candidate_inner_eq
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 vc,
    fullCenterColumnCandidateUCompatible_permutePhase6_iff
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 vc (2 / 125 : ℝ)⟩

/-- Concrete non-vacuous specializations of
`not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le` at
`SignedSeed.canonicalSigns` (`(0, 0)`, `sc = 1 / 36`) and
`SignedSeed.flipCol1 SignedSeed.canonicalSigns` (`(4, 5)`, `sc = 0` and `sc = 2 / 125 = 0.016`). -/
example :
    ¬ fullCenterColumnCandidateUCompatible SignedSeed.canonicalSigns 0
      (fullCenterColumnPhase SignedSeed.canonicalSigns 0) (1 / 36 : ℝ) ∧
    ¬ fullCenterColumnCandidateUCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 5) (0 : ℝ) ∧
    ¬ fullCenterColumnCandidateUCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 5) (2 / 125 : ℝ) :=
  ⟨not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
      SignedSeed.canonicalSigns 0 0 (le_refl (1 / 36)),
    not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 5 (by norm_num : (0 : ℝ) ≤ 1 / 36),
    not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 4 5 (by norm_num : (2 / 125 : ℝ) ≤ 1 / 36)⟩

/-- Concrete specialization of `four_basis_signed_seed_fullCenter_column_u_compatible` at
Stage C fine cycle radius `sc = 2 / 125 = 0.016` and signed-center column radius `1 / 36`. -/
example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6),
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ)
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6, fullCenterColumnCandidateUCompatible b_sign j vc (2 / 125 : ℝ)) ∧
          (∀ k : Fin 6,
            ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b_sign k) (1 / 36 : ℝ)
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) := by
  obtain ⟨b_sign, hgood, B, hFam, _hB0, _hColBall, hU⟩ :=
    four_basis_signed_seed_fullCenter_column_u_compatible b hb s hEnergy hE hB hC
  exact ⟨b_sign, hgood, B, hFam, fun p =>
    ⟨fun vc hψ j => (hU p).1 vc (2 / 125 : ℝ) (by norm_num) hψ j,
      fun k => (hU p).2 k (1 / 36 : ℝ) (by norm_num) (le_refl (1 / 36))⟩⟩

/-- Concrete specialization of `canonicalFrobeniusCandidateCompatible_imp_uCompatible` and
`centerPerturbedCandidate_inBall_imp_uCompatible` at Stage C fine cycle radius
`sc = 2 / 125 = 0.016`. -/
example (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6 : ℝ) ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) ψ) (j : Fin 6) :
    canonicalFrobeniusCandidateCompatible (1 / 6 : ℝ) j vc (2 / 125 : ℝ) ∧
      canonicalColumnCandidateUCompatible j vc (2 / 125 : ℝ) :=
  centerPerturbedCandidate_inBall_imp_uCompatible vc (2 / 125 : ℝ) (by norm_num) ψ hCan hψ j

/-- Concrete specialization of `centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le` at
canonical column `0` for `sc = 0`, `sc = 2 / 125 = 0.016`, and `sc = 1 / 36`. -/
example (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6 : ℝ) ψ) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase 0) (0 : ℝ) ψ ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase 0) (2 / 125 : ℝ) ψ ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase 0) (1 / 36 : ℝ) ψ :=
  ⟨centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le 0
      le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 36) ψ hCan,
    centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le 0
      (by norm_num : (0 : ℝ) ≤ 2 / 125) (by norm_num : (2 / 125 : ℝ) ≤ 1 / 36) ψ hCan,
    centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le 0
      (by norm_num : (0 : ℝ) ≤ 1 / 36) (le_refl (1 / 36)) ψ hCan⟩

/-- Concrete specialization of `no_complete_four_bases_of_signed_seed_pruned_ball_graphs` for a
uniform Stage C fine-radius cover `s_ball = fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hno_pruned : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : CanonicalUCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => v a'.1)
        (fun _ : CanonicalUCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => (2 / 125 : ℝ)))
      (ballPairUnbiasedGraph
        (fun a' : CanonicalUCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => v a'.1)
        (fun _ : CanonicalUCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => (2 / 125 : ℝ))))
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (2 / 125 : ℝ) ψ) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_pruned_ball_graphs b s_seed hEnergy hE hB hC
    v (fun _ => (2 / 125 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩) hno_pruned hcover

/-- Concrete specialization of `no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs`
for a uniform Stage C fine-radius cover `s_ball = fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hno_frob : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : CanonicalFrobeniusCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => v a'.1)
        (fun _ : CanonicalFrobeniusCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => (2 / 125 : ℝ)))
      (ballPairUnbiasedGraph
        (fun a' : CanonicalFrobeniusCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => v a'.1)
        (fun _ : CanonicalFrobeniusCompatibleIndex v (fun _ : ι => (2 / 125 : ℝ)) => (2 / 125 : ℝ))))
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (2 / 125 : ℝ) ψ) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs b s_seed hEnergy hE hB hC
    v (fun _ => (2 / 125 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩) hno_frob hcover

/-- Concrete specialization of `fullCenter_perturbedCandidate_inBall_imp_uCompatible` and
`fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le` at unitary sign centers
`SignedSeed.canonicalSigns` and `SignedSeed.flipCol1 SignedSeed.canonicalSigns`, column `0`,
and radii `sc = 2 / 125 = 0.016` and `sc = 1 / 36`. -/
example (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan0 : CenterPerturbedCandidate (SignedSeed.fullCenter SignedSeed.canonicalSigns) (1 / 6 : ℝ) ψ)
    (hCan1 : CenterPerturbedCandidate
      (SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) (1 / 6 : ℝ) φ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc (2 / 125 : ℝ) φ) :
    fullCenterFrobeniusCandidateCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) (1 / 6 : ℝ) 0 vc (2 / 125 : ℝ) ∧
    fullCenterColumnCandidateUCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 0 vc (2 / 125 : ℝ) ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fullCenterColumnPhase SignedSeed.canonicalSigns 0) (1 / 36 : ℝ) ψ ∧
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fullCenterColumnPhase (SignedSeed.flipCol1 SignedSeed.canonicalSigns) 0) (1 / 36 : ℝ) φ :=
  ⟨(fullCenter_perturbedCandidate_inBall_imp_uCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) rfl vc (2 / 125 : ℝ)
      (by norm_num) φ hCan1 hφ 0).1,
    (fullCenter_perturbedCandidate_inBall_imp_uCompatible
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) rfl vc (2 / 125 : ℝ)
      (by norm_num) φ hCan1 hφ 0).2,
    fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le
      SignedSeed.canonicalSigns SignedSeed.canonicalSigns_good 0
      (by norm_num : (0 : ℝ) ≤ 1 / 36) (le_refl (1 / 36)) ψ hCan0,
    fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le
      (SignedSeed.flipCol1 SignedSeed.canonicalSigns) rfl 0
      (by norm_num : (0 : ℝ) ≤ 1 / 36) (le_refl (1 / 36)) φ hCan1⟩

/-- Concrete specialization of `fullCenter_perturbedCandidate_cover_pruned_uCompatible`,
`fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible`, and
`fullCenterUCompatibleIndex_to_canonical_left_inv` at
`SignedSeed.flipCol1 SignedSeed.canonicalSigns` and uniform Stage C fine radius
`s_ball = fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hcover : ∀ ψ,
      CenterPerturbedCandidate
        (SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (2 / 125 : ℝ) ψ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate
      (SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) (1 / 6) ψ) :
    let b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns
    let s0 : ι → ℝ := fun _ => (2 / 125 : ℝ)
    (∃ a' : FullCenterUCompatibleIndex b0 v s0,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (2 / 125 : ℝ) ψ ∧
      canonicalUCompatibleIndex_to_fullCenter b0 v s0
        (fullCenterUCompatibleIndex_to_canonical b0 v s0 a') = a') ∧
    (∃ a' : FullCenterFrobeniusCompatibleIndex b0 v s0,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (2 / 125 : ℝ) ψ ∧
      canonicalFrobeniusCompatibleIndex_to_fullCenter b0 v s0
        (fullCenterFrobeniusCompatibleIndex_to_canonical b0 v s0 a') = a') := by
  intro b0 s0
  obtain ⟨aU, haU⟩ := fullCenter_perturbedCandidate_cover_pruned_uCompatible
    b0 rfl v s0 (fun _ => by norm_num) hcover ψ hCan
  obtain ⟨aF, haF⟩ := fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible
    b0 rfl v s0 (fun _ => by norm_num) hcover ψ hCan
  exact ⟨⟨aU, haU, fullCenterUCompatibleIndex_to_canonical_left_inv b0 v s0 aU⟩,
    ⟨aF, haF, fullCenterFrobeniusCompatibleIndex_to_canonical_left_inv b0 v s0 aF⟩⟩

/-- Concrete specialization of `fullCenterUCompatibleIndex_equiv_canonical`,
`fullCenterFrobeniusCompatibleIndex_equiv_canonical`,
`no_complete_four_bases_of_fullCenter_pruned_ball_graphs`, and
`no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs` at
`b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns` and uniform Stage C fine radius
`s0 := fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*} (b : Fin 4 → Basis6)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b -
        SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) ≤ 1 / 6)
    (hcover : ∀ ψ,
      CenterPerturbedCandidate
        (SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (2 / 125 : ℝ) ψ)
    (hnoU : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : FullCenterUCompatibleIndex
          (SignedSeed.flipCol1 SignedSeed.canonicalSigns) v (fun _ => (2 / 125 : ℝ)) => v a'.1)
        (fun _ => (2 / 125 : ℝ)))
      (ballPairUnbiasedGraph
        (fun a' : FullCenterUCompatibleIndex
          (SignedSeed.flipCol1 SignedSeed.canonicalSigns) v (fun _ => (2 / 125 : ℝ)) => v a'.1)
        (fun _ => (2 / 125 : ℝ))))
    (hnoF : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : FullCenterFrobeniusCompatibleIndex
          (SignedSeed.flipCol1 SignedSeed.canonicalSigns) v (fun _ => (2 / 125 : ℝ)) => v a'.1)
        (fun _ => (2 / 125 : ℝ)))
      (ballPairUnbiasedGraph
        (fun a' : FullCenterFrobeniusCompatibleIndex
          (SignedSeed.flipCol1 SignedSeed.canonicalSigns) v (fun _ => (2 / 125 : ℝ)) => v a'.1)
        (fun _ => (2 / 125 : ℝ)))) :
    let b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns
    let s0 : ι → ℝ := fun _ => (2 / 125 : ℝ)
    (∀ a' : CanonicalUCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b0) (v a)) s0,
      (fullCenterUCompatibleIndex_equiv_canonical b0 v s0)
        ((fullCenterUCompatibleIndex_equiv_canonical b0 v s0).symm a') = a') ∧
    (∀ a' : CanonicalFrobeniusCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b0) (v a)) s0,
      (fullCenterFrobeniusCompatibleIndex_equiv_canonical b0 v s0)
        ((fullCenterFrobeniusCompatibleIndex_equiv_canonical b0 v s0).symm a') = a') ∧
    ¬ BasisMUBFamily b ∧ ¬ BasisMUBFamily b := by
  intro b0 s0
  refine ⟨fun a' => fullCenterUCompatibleIndex_to_canonical_right_inv b0 v s0 a',
    fun a' => fullCenterFrobeniusCompatibleIndex_to_canonical_right_inv b0 v s0 a',
    no_complete_four_bases_of_fullCenter_pruned_ball_graphs
      b b0 rfl v s0 hFrob (fun _ => by norm_num) (fun _ => by norm_num) hcover hnoU,
    no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs
      b b0 rfl v s0 hFrob (fun _ => by norm_num) (fun _ => by norm_num) hcover hnoF⟩

/-- Concrete specialization of `ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff`,
`ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff`,
`ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`,
`ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`,
`no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs`, and
`no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs` at
`b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns` and uniform Stage C fine radius
`s0 := fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (2 / 125 : ℝ) ψ)
    (hnoU : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (fun _ => (2 / 125 : ℝ)) => v b0 a'.1)
          (fun _ => (2 / 125 : ℝ)))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (fun _ => (2 / 125 : ℝ)) => v b0 a'.1)
          (fun _ => (2 / 125 : ℝ))))
    (hnoF : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (fun _ => (2 / 125 : ℝ)) => v b0 a'.1)
          (fun _ => (2 / 125 : ℝ)))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (fun _ => (2 / 125 : ℝ)) => v b0 a'.1)
          (fun _ => (2 / 125 : ℝ)))) :
    let b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns
    let s0 : ι → ℝ := fun _ => (2 / 125 : ℝ)
    (∀ a c : FullCenterUCompatibleIndex b0 (v b0) s0,
      (ballPairOrthogonalGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)
        (fullCenterUCompatibleIndex_to_canonical b0 (v b0) s0 a)
        (fullCenterUCompatibleIndex_to_canonical b0 (v b0) s0 c) ↔
      ballPairOrthogonalGraph
        (fun x : FullCenterUCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1) a c) ∧
      (ballPairUnbiasedGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)
        (fullCenterUCompatibleIndex_to_canonical b0 (v b0) s0 a)
        (fullCenterUCompatibleIndex_to_canonical b0 (v b0) s0 c) ↔
      ballPairUnbiasedGraph
        (fun x : FullCenterUCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1) a c)) ∧
    (∀ a c : FullCenterFrobeniusCompatibleIndex b0 (v b0) s0,
      (ballPairOrthogonalGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)
        (fullCenterFrobeniusCompatibleIndex_to_canonical b0 (v b0) s0 a)
        (fullCenterFrobeniusCompatibleIndex_to_canonical b0 (v b0) s0 c) ↔
      ballPairOrthogonalGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1) a c) ∧
      (ballPairUnbiasedGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)
        (fullCenterFrobeniusCompatibleIndex_to_canonical b0 (v b0) s0 a)
        (fullCenterFrobeniusCompatibleIndex_to_canonical b0 (v b0) s0 c) ↔
      ballPairUnbiasedGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1) a c)) ∧
    ¬ BasisMUBFamily b ∧ ¬ BasisMUBFamily b := by
  intro b0 s0
  refine ⟨fun a c =>
      ⟨ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff b0 (v b0) s0 a c,
        ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff b0 (v b0) s0 a c⟩,
    fun a c =>
      ⟨ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff b0 (v b0) s0 a c,
        ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff b0 (v b0) s0 a c⟩,
    no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs
      b s_seed hEnergy hE hB hC v (fun _ _ => (2 / 125 : ℝ))
      (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) hcover hnoU,
    no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs
      b s_seed hEnergy hE hB hC v (fun _ _ => (2 / 125 : ℝ))
      (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) hcover hnoF⟩

/-- Concrete specialization of `twoSixPattern_fullCenterUCompatibleIndex_iff_canonical`,
`twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical`,
`no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs`,
`no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs`,
`no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs`, and
`no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs`
at `b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns` and uniform Stage C fine radius
`s0 := fun _ => 2 / 125 = 0.016`. -/
example {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b -
        SignedSeed.fullCenter (SignedSeed.flipCol1 SignedSeed.canonicalSigns)) ≤ 1 / 6)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (2 / 125 : ℝ) ψ)
    (hno_canU : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i))
              (fun _ => (2 / 125 : ℝ)) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun _ => (2 / 125 : ℝ)))
        (ballPairUnbiasedGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i))
              (fun _ => (2 / 125 : ℝ)) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun _ => (2 / 125 : ℝ))))
    (hno_canF : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i))
              (fun _ => (2 / 125 : ℝ)) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun _ => (2 / 125 : ℝ)))
        (ballPairUnbiasedGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i))
              (fun _ => (2 / 125 : ℝ)) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun _ => (2 / 125 : ℝ)))) :
    let b0 := SignedSeed.flipCol1 SignedSeed.canonicalSigns
    let s0 : ι → ℝ := fun _ => (2 / 125 : ℝ)
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterUCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterUCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1))) ∧
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) s0 =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
        (fun x => s0 x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b0 (v b0) s0 => v b0 x.1)
        (fun x => s0 x.1))) ∧
    ¬ BasisMUBFamily b ∧ ¬ BasisMUBFamily b ∧
    ¬ BasisMUBFamily b ∧ ¬ BasisMUBFamily b := by
  intro b0 s0
  refine ⟨twoSixPattern_fullCenterUCompatibleIndex_iff_canonical b0 (v b0) s0,
    twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical b0 (v b0) s0,
    no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs
      b b0 rfl (v b0) s0 hFrob (fun _ => by norm_num) (fun _ => by norm_num)
      (hcover b0 rfl) (hno_canU b0 rfl),
    no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs
      b b0 rfl (v b0) s0 hFrob (fun _ => by norm_num) (fun _ => by norm_num)
      (hcover b0 rfl) (hno_canF b0 rfl),
    no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs
      b s_seed hEnergy hE hB hC v (fun _ _ => (2 / 125 : ℝ))
      (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) hcover hno_canU,
    no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs
      b s_seed hEnergy hE hB hC v (fun _ _ => (2 / 125 : ℝ))
      (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) hcover hno_canF⟩

end ConcreteRadiusSpecializations

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unnormalized_overlap_perturbation_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.commonCandidate_imp_centerPerturbedCandidate
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_dephased_same_input_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_frobenius_polynomial_cover
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_dephased_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_center_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.signed_seed_eight_center_same_input_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.signed_seed_full_matrix_same_input_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.permuteState_flat
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inner_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.isFamily_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.permuteState_cycleVector
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inner_submatrix_column_eq_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inner_normalizeHadamard_submatrix_eq_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.spectralFrobenius_submatrix_equiv
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.commonCandidate_submatrix_imp_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_submatrix_imp_permuteState
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_eq_submatrix_canonicalCenter
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_fullCenter_imp_canonicalCenter
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_submatrix_center_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.signed_seed_canonical_center_same_input_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_canonical_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.permutePhase6_fullCenterCyclePhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_fullCenterCyclePhase_imp_canonicalCyclePhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.actual_source_permuted_columns_in_canonical_cycle_ball
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_signed_seed_canonical_cycle_ball_bridge
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycle_inner_two_centers
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.phase6_l1_le_sqrt6_mul
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_inner_perturbation_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_pair_inner_norm_diff_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_pair_inner_ne_zero
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_pair_inner_normSq_ne_one_div_six
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_inner_self
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.pair_ball_overlap_budget_at_one_div_36
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_one_div_36_same_center_ne_zero_and_ne_one_div_six
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.normalizeHadamard_canonicalCenter_eq_cycleVector
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalCyclePhase_column_inner_eq_zero
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.pair_ball_overlap_budget_lt_sixthAmplitude_at_one_div_36
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.inBall_one_div_36_distinct_canonical_columns_normSq_ne_one_div_six
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairUnbiasedGraph
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_sound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairUnbiasedGraph_sound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_analytic_center_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalColumnRadius
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_canonicalColumnPhase_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_ballPairUnbiasedGraph_canonicalColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_twoSixPattern_canonicalColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.permutePhase6_fullCenterColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_fullCenterColumnPhase_inner_eq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_fullCenterColumnPhase_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_ballPairUnbiasedGraph_fullCenterColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_twoSixPattern_fullCenterColumnPhase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_mem_inBall_zero
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_inBall_center_overlap_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonical_column_ball_candidate_center_overlap_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_perturbedCandidate_inBall_center_overlap_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_column_ball_candidate_center_overlap_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_signed_seed_canonical_column_candidate_overlap_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalColumnCandidateUCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalColumnCandidateUCompatible_mono
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalColumnCandidateUCompatible_canonicalColumnPhase_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_signed_seed_canonical_column_u_compatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterColumnCandidateUCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterColumnCandidateUCompatible_mono
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_fullCenterColumnPhase_candidate_inner_eq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterColumnCandidateUCompatible_permutePhase6_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_signed_seed_fullCenter_column_u_compatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalFrobeniusCandidateCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.frobenius_one_div_six_lt_column_ball_one_div_36
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalFrobeniusCandidateCompatible_imp_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_inBall_imp_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.CanonicalUCompatibleIndex
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_cover_pruned_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.CanonicalFrobeniusCompatibleIndex
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalFrobeniusCompatibleIndex_to_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalFrobeniusCompatibleIndex_to_uCompatible_injective
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.centerPerturbedCandidate_cover_pruned_frobeniusCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCandidateCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCandidateCompatible_permutePhase6_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCandidateCompatible_imp_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_perturbedCandidate_inBall_imp_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.FullCenterUCompatibleIndex
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.FullCenterFrobeniusCompatibleIndex
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_to_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterUCompatibleIndex_to_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalUCompatibleIndex_to_fullCenter
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterUCompatibleIndex_to_canonical_left_inv
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_to_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.canonicalFrobeniusCompatibleIndex_to_fullCenter
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_to_canonical_left_inv
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_perturbedCandidate_cover_pruned_uCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterUCompatibleIndex_to_canonical_right_inv
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_to_canonical_right_inv
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterUCompatibleIndex_equiv_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.fullCenterFrobeniusCompatibleIndex_equiv_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_fullCenter_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.cycleVector_permutePhase6_inner_eq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_permutePhase6_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairUnbiasedGraph_permutePhase6_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.twoSixPattern_map_of_imp
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.twoSixPattern_equiv_iff
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.twoSixPattern_fullCenterUCompatibleIndex_iff_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs

end QuantumAlgorithm.Tests.MUB6ExclusionCoverageBridgeRegression
