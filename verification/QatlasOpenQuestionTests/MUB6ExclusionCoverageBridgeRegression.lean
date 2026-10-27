import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ExclusionCoverageBridge

/-! Strict literal-type regression and nonvacuous specialization consumers for
`MUB6ExclusionCoverageBridge`. -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6ExclusionCoverageBridgeRegression

section LiteralTypeBindings

example : ∀ (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6),
    ‖A i j‖ ≤ QuantumAlgorithm.spectralFrobenius A :=
  entry_norm_le_frobenius_six

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (i j : Fin 6), ‖H i j - H0 i j‖ ≤ r_H :=
  entry_sub_norm_le_of_frobenius_le

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
    (∀ i j, Complex.normSq (H i j) = 1) →
    ∀ (i j : Fin 6), ‖H i j‖ ≤ 1 :=
  flat_entry_norm_le_one

example : ∀ (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6),
    (∑ i : Fin 6, Complex.normSq (A i j)) ≤
      QuantumAlgorithm.spectralFrobenius A ^ 2 :=
  column_normSq_le_frobenius_sq

example : ∀ (x y : QuantumAlgorithm.QState (Fin 6)),
    Complex.normSq (QuantumAlgorithm.Inner x y) ≤
      (∑ i : Fin 6, Complex.normSq (x i)) *
        (∑ i : Fin 6, Complex.normSq (y i)) :=
  normSq_inner_le

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.QState (Fin 6)),
    QuantumAlgorithm.Inner (fun i => H i j) v -
      QuantumAlgorithm.Inner (fun i => H0 i j) v =
      QuantumAlgorithm.Inner (fun i => (H - H0) i j) v :=
  inner_column_sub

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.QState (Fin 6)),
    Complex.normSq (QuantumAlgorithm.Inner (fun i => H i j) v -
      QuantumAlgorithm.Inner (fun i => H0 i j) v) ≤
      QuantumAlgorithm.spectralFrobenius (H - H0) ^ 2 *
        (∑ i : Fin 6, Complex.normSq (v i)) :=
  inner_column_diff_normSq_le

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (v : QuantumAlgorithm.QState (Fin 6)),
      (∀ i, Complex.normSq (v i) = 1) →
      ∀ (j : Fin 6),
        ‖QuantumAlgorithm.Inner (fun i => H i j) v -
          QuantumAlgorithm.Inner (fun i => H0 i j) v‖ ≤ Real.sqrt 6 * r_H :=
  unnormalized_column_overlap_diff_bound

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (v : QuantumAlgorithm.QState (Fin 6)),
      (∀ i, Complex.normSq (v i) = 1) →
      ∀ (j : Fin 6),
        Complex.normSq (QuantumAlgorithm.Inner (fun i => H i j) v) = 6 →
        |‖QuantumAlgorithm.Inner (fun i => H0 i j) v‖ - Real.sqrt 6| ≤
            Real.sqrt 6 * r_H ∧
          |Complex.normSq (QuantumAlgorithm.Inner (fun i => H0 i j) v) - 6| ≤
            6 * r_H * (2 + r_H) :=
  unnormalized_overlap_perturbation_bridge

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (θ : Fin 5 → ℝ),
      QuantumAlgorithm.MUB6Phase.Exact.PhaseSolution H θ →
      ∀ (j : Fin 5),
        |QuantumAlgorithm.MUB6Root.residual H0 θ j| ≤ 6 * r_H * (2 + r_H) :=
  phaseSolution_center_residual_bound

example : ∀ (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (H - H0) ≤ r_H →
    ∀ (ψ : QuantumAlgorithm.QState (Fin 6)),
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H ψ →
      CenterPerturbedCandidate H0 r_H ψ :=
  commonCandidate_imp_centerPerturbedCandidate

example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    let H := dephasedFourBasisHadamard b
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (H i j) = 1) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.QState (Fin 6),
      QuantumAlgorithm.MUB.IsFamily B ∧
      (∀ j, B 0 j = QuantumAlgorithm.Ket j) ∧
      (∀ j, B 1 j = fun i => QuantumAlgorithm.MUB.normalizeHadamard H i j) ∧
      (∀ p : QuantumAlgorithm.MUB6Global.Slot,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
          (B (QuantumAlgorithm.MUB6Global.extraIndex p.1) p.2)) :=
  four_basis_dephased_same_input_bridge

example : ∀ (b : Fin 4 → Basis6)
    (A : QuantumAlgorithm.MUB6Root.QSource) (eta : ℚ),
    QuantumAlgorithm.spectralFrobenius
      (dephasedFourBasisHadamard b - QuantumAlgorithm.MUB6Root.sourceCast A) ≤ (eta : ℝ) →
    ∀ (c : QuantumAlgorithm.MUB6Root.CoverTree 5 48),
      QuantumAlgorithm.MUB6Root.coverCheck
        QuantumAlgorithm.MUB6Root.phaseTarget
        (QuantumAlgorithm.MUB6Root.polynomialBoundsCheck A eta)
        QuantumAlgorithm.MUB6Root.phaseRoot c = true →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_frobenius_polynomial_cover

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (v : ι → QuantumAlgorithm.MUB6Global.Phase6) (s : ι → ℝ),
    (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
    ∀ (O U : ι → ι → Prop),
      ¬ QuantumAlgorithm.MUB6Global.TwoSixPattern O U →
      (∀ a c ψ φ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
        QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
        QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
        QuantumAlgorithm.Inner ψ φ = 0 → O a c) →
      (∀ a c ψ φ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
        QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
        QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
        Complex.normSq (QuantumAlgorithm.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
      (∀ ψ,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
        ∃ a, QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ) →
      ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_dephased_ball_graphs

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius (dephasedFourBasisHadamard b - H0) ≤ r_H →
    ∀ (v : ι → QuantumAlgorithm.MUB6Global.Phase6) (s : ι → ℝ),
      (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.MUB6Global.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
          QuantumAlgorithm.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
          Complex.normSq (QuantumAlgorithm.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
          ∃ a, QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ) →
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
        QuantumAlgorithm.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison (SignedSeed.vertex b_sign)) < 1 / 4) ∧
      (∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.QState (Fin 6),
        QuantumAlgorithm.MUB.IsFamily B ∧
        (∀ j, B 0 j = QuantumAlgorithm.Ket j) ∧
        (∀ j, B 1 j = fun i => QuantumAlgorithm.MUB.normalizeHadamard H i j) ∧
        (∀ p : QuantumAlgorithm.MUB6Global.Slot,
          QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
            (B (QuantumAlgorithm.MUB6Global.extraIndex p.1) p.2))) :=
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
        QuantumAlgorithm.spectralFrobenius
          (H - SignedSeed.fullCenter b_sign) ^ 2 < 663169 / 26214400 ∧
        QuantumAlgorithm.spectralFrobenius (H - SignedSeed.fullCenter b_sign) < 1 / 6 ∧
        (∀ i j, |φ i j| ≤ 1 / 6) ∧
        (∀ i j, H i j = SignedSeed.fullCenter b_sign i j *
          Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) ∧
        Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
        Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 ∧
        ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.QState (Fin 6),
          QuantumAlgorithm.MUB.IsFamily B ∧
          (∀ j, B 0 j = QuantumAlgorithm.Ket j) ∧
          (∀ j, B 1 j = fun i => QuantumAlgorithm.MUB.normalizeHadamard H i j) ∧
          (∀ p : QuantumAlgorithm.MUB6Global.Slot,
            QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
              (B (QuantumAlgorithm.MUB6Global.extraIndex p.1) p.2) ∧
            CenterPerturbedCandidate (SignedSeed.fullCenter b_sign) (1 / 6)
              (B (QuantumAlgorithm.MUB6Global.extraIndex p.1) p.2)) :=
  signed_seed_full_matrix_same_input_bridge

example : ∀ (σ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.QState (Fin 6)),
    (∀ i, Complex.normSq (ψ i) = (1 : ℝ) / 6) →
    ∀ (i : Fin 6), Complex.normSq (permuteState σ ψ i) = (1 : ℝ) / 6 :=
  permuteState_flat

example : ∀ (σ : Equiv.Perm (Fin 6))
    (ψ φ : QuantumAlgorithm.QState (Fin 6)),
    QuantumAlgorithm.Inner (permuteState σ ψ) (permuteState σ φ) =
      QuantumAlgorithm.Inner ψ φ :=
  inner_permuteState

example : ∀ {k : ℕ} (σ : Equiv.Perm (Fin 6))
    (B : Fin k → Fin 6 → QuantumAlgorithm.QState (Fin 6)),
    QuantumAlgorithm.MUB.IsFamily B →
    QuantumAlgorithm.MUB.IsFamily (fun r j => permuteState σ (B r j)) :=
  isFamily_permuteState

example : ∀ (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.MUB6Global.Phase6),
    permuteState σ (QuantumAlgorithm.MUB6Global.cycleVector v) =
      QuantumAlgorithm.MUB6Global.cycleVector (permutePhase6 σ v) :=
  permuteState_cycleVector

example : ∀ (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.MUB6Global.Phase6) (s : ℝ)
    (ψ : QuantumAlgorithm.QState (Fin 6)),
    QuantumAlgorithm.MUB6Global.InBall v s ψ →
    QuantumAlgorithm.MUB6Global.InBall (permutePhase6 σ v) s (permuteState σ ψ) :=
  inBall_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.QState (Fin 6)) (j : Fin 6),
    QuantumAlgorithm.Inner (fun i => (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Inner (fun i => M i (τ j)) (permuteState σ ψ) :=
  inner_submatrix_column_eq_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.QState (Fin 6)) (j : Fin 6),
    QuantumAlgorithm.Inner
      (fun i => QuantumAlgorithm.MUB.normalizeHadamard (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Inner
        (fun i => QuantumAlgorithm.MUB.normalizeHadamard M i (τ j))
        (permuteState σ ψ) :=
  inner_normalizeHadamard_submatrix_eq_permuteState

example : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
    QuantumAlgorithm.spectralFrobenius (M.submatrix σ τ) =
      QuantumAlgorithm.spectralFrobenius M :=
  spectralFrobenius_submatrix_equiv

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.QState (Fin 6)),
    QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (M.submatrix σ τ) ψ →
    QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate M (permuteState σ ψ) :=
  commonCandidate_submatrix_imp_permuteState

example : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ)
    (ψ : QuantumAlgorithm.QState (Fin 6)),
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
    ∀ (r_H : ℝ) (ψ : QuantumAlgorithm.QState (Fin 6)),
      CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ →
      CenterPerturbedCandidate SignedSeed.canonicalCenter r_H
        (permuteState (SignedSeed.centerRowPerm b) ψ) :=
  centerPerturbedCandidate_fullCenter_imp_canonicalCenter

example : ∀ {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ),
    QuantumAlgorithm.spectralFrobenius
      (dephasedFourBasisHadamard b - H0.submatrix σ τ) ≤ r_H →
    ∀ (v : ι → QuantumAlgorithm.MUB6Global.Phase6) (s : ι → ℝ),
      (∀ a, 0 ≤ s a ∧ s a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.MUB6Global.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
          QuantumAlgorithm.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate H0 r_H ψ →
          CenterPerturbedCandidate H0 r_H φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s c) φ →
          Complex.normSq (QuantumAlgorithm.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
          ∃ a, QuantumAlgorithm.MUB6Global.InBall (v a) (s a) ψ) →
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
        QuantumAlgorithm.spectralFrobenius
          (H - SignedSeed.canonicalCenter.submatrix
            (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign)) < 1 / 6 ∧
        ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.QState (Fin 6),
          QuantumAlgorithm.MUB.IsFamily B_can ∧
          (∀ p : QuantumAlgorithm.MUB6Global.Slot,
            CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
              (B_can (QuantumAlgorithm.MUB6Global.extraIndex p.1) p.2)) :=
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
    ∀ (v : ι → QuantumAlgorithm.MUB6Global.Phase6) (s_ball : ι → ℝ),
      (∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10) →
      ∀ (O U : ι → ι → Prop),
        ¬ QuantumAlgorithm.MUB6Global.TwoSixPattern O U →
        (∀ a c ψ φ,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s_ball a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s_ball c) φ →
          QuantumAlgorithm.Inner ψ φ = 0 → O a c) →
        (∀ a c ψ φ,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
          QuantumAlgorithm.MUB6Global.InBall (v a) (s_ball a) ψ →
          QuantumAlgorithm.MUB6Global.InBall (v c) (s_ball c) φ →
          Complex.normSq (QuantumAlgorithm.Inner ψ φ) = (1 : ℝ) / 6 → U a c) →
        (∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
          ∃ a, QuantumAlgorithm.MUB6Global.InBall (v a) (s_ball a) ψ) →
        ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_canonical_ball_graphs

end LiteralTypeBindings

section ConcreteRadiusSpecializations

/-- At Frobenius radius `r_H = 1/6`, the unnormalized squared overlap against `H0`
shifts by at most `13/6` from `6`, hence lies in `[23/6, 49/6]`. -/
example (H H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (hFrob : QuantumAlgorithm.spectralFrobenius (H - H0) ≤ (1 / 6 : ℝ))
    (v : QuantumAlgorithm.QState (Fin 6))
    (hv : ∀ i, Complex.normSq (v i) = 1) (j : Fin 6)
    (hunbiased : Complex.normSq (QuantumAlgorithm.Inner (fun i => H i j) v) = 6) :
    |Complex.normSq (QuantumAlgorithm.Inner (fun i => H0 i j) v) - 6| ≤ (13 / 6 : ℝ) ∧
      (23 / 6 : ℝ) ≤ Complex.normSq (QuantumAlgorithm.Inner (fun i => H0 i j) v) ∧
      Complex.normSq (QuantumAlgorithm.Inner (fun i => H0 i j) v) ≤ (49 / 6 : ℝ) := by
  have h := (unnormalized_overlap_perturbation_bridge H H0 (1 / 6 : ℝ) hFrob v hv j hunbiased).2
  have h13 : (6 : ℝ) * (1 / 6 : ℝ) * (2 + (1 / 6 : ℝ)) = 13 / 6 := by norm_num
  rw [h13] at h
  have habs := abs_le.mp h
  refine ⟨h, by linarith, by linarith⟩

/-- At Frobenius radius `r_H = 1/6`, the normalized squared overlap against `normalizeHadamard H0`
shifts by at most `13/216` from `1/6`, hence lies in `[23/216, 49/216]`. -/
example (H H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (hFrob : QuantumAlgorithm.spectralFrobenius (H - H0) ≤ (1 / 6 : ℝ))
    (ψ : QuantumAlgorithm.QState (Fin 6))
    (hCan : QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H ψ) (j : Fin 6) :
    |Complex.normSq (QuantumAlgorithm.Inner
        (fun i => QuantumAlgorithm.MUB.normalizeHadamard H0 i j) ψ) - (1 : ℝ) / 6| ≤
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
    QuantumAlgorithm.spectralFrobenius (SignedSeed.fullCenter b) =
      QuantumAlgorithm.spectralFrobenius SignedSeed.canonicalCenter := by
  rw [fullCenter_eq_submatrix_canonicalCenter b hb]
  exact spectralFrobenius_submatrix_equiv SignedSeed.canonicalCenter
    (SignedSeed.centerRowPerm b) (SignedSeed.centerColPerm b)

/-- Concrete orbit transport at `r_H = 1/6`: any `CenterPerturbedCandidate (fullCenter b) (1/6) ψ`
for a unitary sign vertex `b` maps via `permuteState (centerRowPerm b)` to a state whose
normalized squared overlaps against `canonicalCenter` all lie within `13/216` of `1/6`. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (ψ : QuantumAlgorithm.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6 : ℝ) ψ)
    (j : Fin 6) :
    |Complex.normSq (QuantumAlgorithm.Inner
        (fun i => QuantumAlgorithm.MUB.normalizeHadamard SignedSeed.canonicalCenter i j)
        (permuteState (SignedSeed.centerRowPerm b) ψ)) - (1 : ℝ) / 6| ≤
      (13 / 216 : ℝ) := by
  have h := ((centerPerturbedCandidate_fullCenter_imp_canonicalCenter
    b hb (1 / 6 : ℝ) ψ hCan).2 j).2
  norm_num at h ⊢
  exact h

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

end QuantumAlgorithm.Tests.MUB6ExclusionCoverageBridgeRegression
