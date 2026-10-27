import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.StageAConcreteJacobian

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix

namespace QuantumAlgorithm.OpenQuestions.MUB6.StageAConcreteJacobianTests

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∑ k, s k ^ 2) ≤ Rs ^ 2 →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
      ∃ rhoX rhoY : ℂ,
        (∀ r : Fin 4,
          stageASeedConstant a b c r +
            stageASeedLinear a b c s r +
            stageASeedRemainder rhoX rhoY r = 0) ∧
        Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2 ∧
        Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2 :=
  @stage_a_seed_equations_from_shared

example :
    ∀ (x : Fin 4 → ℝ) (rhoX rhoY : ℂ) (Rs : ℝ),
      Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2 →
      Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2 →
      (∑ r : Fin 4, -(x r * stageASeedRemainder rhoX rhoY r)) ≤
        (Rs ^ 2 / 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) :=
  @stage_a_seed_remainder_bound

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (r : Fin 4),
      (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)
        (Fin.castAdd 16 r) = stageASeedLinear a b c s r :=
  @stageAJacobian_mulVec_seed

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16),
      (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)
        (Fin.natAdd 4 i) =
          (star (D i) * stageALinearPerturbation Jseed Jtheta s theta i).re :=
  @stageAJacobian_mulVec_flat

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ),
      -(Fin.append x y ⬝ᵥ
          (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)) =
        (∑ r : Fin 4, -(x r * stageASeedLinear a b c s r)) +
          (∑ i : Fin 16,
            -(y i * (star (D i) *
              stageALinearPerturbation Jseed Jtheta s theta i).re)) :=
  @stageAJacobian_dotProduct_mulVec

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (coeff : Fin 16 → ℝ) (y : Fin 16 → ℝ),
      (∀ i : Fin 16, ∀ k : Fin 9,
        (star (D i) * Jseed k i).re =
          coeff i * stageASeedJacobianRow a b c 0 k) →
      ∀ k : Fin 9,
        (Fin.append ![-∑ i : Fin 16, y i * coeff i, 0, 0, 0] y ᵥ*
            stageAJacobian a b c D Jseed Jtheta)
          (Fin.castAdd 4 k) = 0 :=
  @stageAJacobian_seed_row_cancellation

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ)
      (D Dactual : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
      (Rs h Er m z2 : ℝ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      0 ≤ Rs →
      (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
      (∀ k : Fin 4, |theta k| ≤ h) →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
      (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) →
      0 ≤ Er →
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation Jseed Jtheta s theta i)) ≤ Er ^ 2 →
      0 ≤ m →
      (∀ i : Fin 16, -y i ≤ m) →
      (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
      stageAConstantDefect a b c D x y ≤
        stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h +
          stageARemainderSupport D x y Rs Er +
          m * z2 / 2 :=
  @stage_a_jacobian_direction_bound

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ)
      (D Dactual : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
      (Rs h Er m z2 : ℝ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      0 ≤ Rs →
      (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
      (∀ k : Fin 4, |theta k| ≤ h) →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
      0 ≤ Er →
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation Jseed Jtheta s theta i)) ≤ Er ^ 2 →
      0 ≤ m →
      (∀ i : Fin 16, -y i ≤ m) →
      (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
      stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h +
        stageARemainderSupport D x y Rs Er +
        m * z2 / 2 <
        stageAConstantDefect a b c D x y →
      ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @not_stage_a_cell_of_jacobian_certificate

example :
    ∀ (A0 T0 B0 G0 Rs h Er z2 : ℝ),
      |T0| ≤ 7 / 12 →
      0 ≤ h →
      h ≤ Real.pi / 256 →
      0 ≤ Er →
      Er ≤ 1 / 8 →
      z2 ≤ (1 / 8) ^ 2 →
      stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
          (fun _ => 0) signedSeedSmallFlatWeights Rs h +
        stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
          (fun _ => 0) signedSeedSmallFlatWeights Rs Er +
        1 * z2 / 2 + 37 / 768 ≤
      stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
        (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights :=
  @signedSeedStageAJacobian_small_margin_positive

example :
    ∀ (j : Fin 64),
      j.val ≤ 23 →
      ∀ (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
        (∀ k : Fin 4, |theta k| ≤ Real.pi / 256) →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 Dactual i -
              signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
              stageALinearPerturbation (fun _ _ => 0)
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_cell_stage_a_excluded

/-- Concrete non-vacuous positive-width cell exclusion at slice `j = 0`
(`Rs = 1/32`, `h = π/256`, `mixAngle 0 = π/256`). -/
example
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle 0) B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 (SignedSeed.mixAngle 0) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle 0) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_cell_stage_a_excluded 0 (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (A0 T0 B0 G0 Rs h Er z2 : ℝ),
      |Real.pi / 2 - T0| ≤ 7 / 12 →
      0 ≤ h →
      h ≤ Real.pi / 256 →
      0 ≤ Er →
      Er ≤ 1 / 8 →
      z2 ≤ (1 / 8) ^ 2 →
      stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
          (fun _ => 0) signedSeedLargeFlatWeights Rs h +
        stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
          (fun _ => 0) signedSeedLargeFlatWeights Rs Er +
        1 * z2 / 2 + 37 / 768 ≤
      stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
        (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights :=
  @signedSeedStageAJacobian_large_margin_positive

example :
    ∀ (j : Fin 64),
      40 ≤ j.val →
      ∀ (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
        (∀ k : Fin 4, |theta k| ≤ Real.pi / 256) →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 Dactual i -
              signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
              stageALinearPerturbation (fun _ _ => 0)
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_large_cell_stage_a_excluded

example :
    ∀ (j : Fin 64),
      SignedSeed.rejectMixing j = true →
      ∀ (A0 B0 G0 Rs h Er z2 : ℝ),
        0 ≤ h →
        h ≤ Real.pi / 256 →
        0 ≤ Er →
        Er ≤ 1 / 8 →
        z2 ≤ (1 / 8) ^ 2 →
        stageALinearSupport
            (signedSeedStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
            (fun _ => 0) (signedSeedBinFlatWeights j) Rs h +
          stageARemainderSupport
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            (fun _ => 0) (signedSeedBinFlatWeights j) Rs Er +
          1 * z2 / 2 + 37 / 768 ≤
        stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
          (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
          (fun _ => 0) (signedSeedBinFlatWeights j) :=
  @signedSeedStageAJacobian_rejected_margin_positive

example :
    ∀ (j : Fin 64),
      SignedSeed.rejectMixing j = true →
      ∀ (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
        (∀ k : Fin 4, |theta k| ≤ Real.pi / 256) →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
        1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ l, SignedSeed.signs l * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 Dactual i -
              signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
              stageALinearPerturbation (fun _ _ => 0)
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_rejected_cell_stage_a_excluded

/-- Concrete non-vacuous positive-width cell exclusion at large-mixing slice `j = 63`
(`Rs = 1/32`, `h = π/256`, `SignedSeed.rejectMixing ⟨63, by decide⟩ = true`). -/
example
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_rejected_cell_stage_a_excluded ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

#print axioms stage_a_seed_equations_from_shared
#print axioms stage_a_seed_remainder_bound
#print axioms stageAJacobian_mulVec_seed
#print axioms stageAJacobian_mulVec_flat
#print axioms stageAJacobian_dotProduct_mulVec
#print axioms stageAJacobian_seed_row_cancellation
#print axioms stage_a_jacobian_direction_bound
#print axioms not_stage_a_cell_of_jacobian_certificate
#print axioms signedSeedStageAJacobian_small_margin_positive
#print axioms signed_seed_small_mixing_stage_a_excluded
#print axioms signed_seed_cell_stage_a_excluded
#print axioms signedSeedStageAJacobian_large_margin_positive
#print axioms signed_seed_large_mixing_stage_a_excluded
#print axioms signed_seed_large_cell_stage_a_excluded
#print axioms signedSeedStageAJacobian_rejected_margin_positive
#print axioms signed_seed_rejected_cell_stage_a_excluded

end QuantumAlgorithm.OpenQuestions.MUB6.StageAConcreteJacobianTests
