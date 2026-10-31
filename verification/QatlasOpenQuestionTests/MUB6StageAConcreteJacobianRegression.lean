import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.StageAConcreteJacobian
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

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
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (coeff : Fin 4 → Fin 16 → ℝ) (y : Fin 16 → ℝ),
      (∀ i : Fin 16, ∀ k : Fin 9,
        (star (D i) * Jseed k i).re =
          ∑ r : Fin 4, coeff r i * stageASeedJacobianRow a b c r k) →
      ∀ k : Fin 9,
        (Fin.append (fun r : Fin 4 => -∑ i : Fin 16, y i * coeff r i) y ᵥ*
            stageAJacobian a b c D Jseed Jtheta)
          (Fin.castAdd 4 k) = 0 :=
  @stageAJacobian_four_row_cancellation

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
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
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
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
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
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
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
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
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
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_rejected_cell_stage_a_excluded ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9),
      (star (D i) * signedSeedCoupledJSeed k i).re =
        (3 / 2 * (D i).re) *
          stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs 0 k :=
  @signedSeedCoupledJSeed_align

example :
    ∀ (j : Fin 64) (A0 T0 B0 G0 : ℝ),
      -∑ i : Fin 16,
          signedSeedBinFlatWeights j i *
            (3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -3 / 2 :=
  @signedSeedBinFlatWeights_sum_re

example :
    ∀ (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9),
      (Fin.append signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) ᵥ*
          signedSeedCoupledStageAJacobian A0 T0 B0 G0)
        (Fin.castAdd 4 k) = 0 :=
  @signedSeedCoupledStageAJacobian_vecMul_seed

example :
    ∀ (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs Er : ℝ),
      stageARemainderSupport D signedSeedCoupledSeedWeights y Rs Er =
        (3 / 4) * Rs ^ 2 + stageARemainderSupport D (fun _ => 0) y Rs Er :=
  @signedSeedCoupledStageAJacobian_remainderSupport

example :
    ∀ (j : Fin 64),
      SignedSeed.rejectMixing j = true →
      ∀ (A0 B0 G0 Rs h Er z2 : ℝ),
        0 ≤ Rs →
        Rs ≤ 1 / 32 →
        0 ≤ h →
        h ≤ Real.pi / 256 →
        0 ≤ Er →
        Er ≤ 1 / 8 →
        z2 ≤ (1 / 8) ^ 2 →
        stageALinearSupport
            (signedSeedCoupledStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
            signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) Rs h +
          stageARemainderSupport
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) Rs Er +
          1 * z2 / 2 + 583 / 12288 ≤
        stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
          (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
          signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) :=
  @signedSeedCoupledStageAJacobian_rejected_margin_positive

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
              stageALinearPerturbation signedSeedCoupledJSeed
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_coupled_rejected_cell_stage_a_excluded

/-- Concrete non-vacuous coupled `--` mode cell exclusion at small-mixing slice `j = 0`
(`x = ![-3/2, 0, 0, 0]`, `Rs = 1/32`, `h = π/256`). -/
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
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0 i -
            stageALinearPerturbation signedSeedCoupledJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_coupled_rejected_cell_stage_a_excluded ⟨0, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-- Concrete non-vacuous coupled `--` mode cell exclusion at large-mixing slice `j = 63`
(`x = ![-3/2, 0, 0, 0]`, `Rs = 1/32`, `h = π/256`). -/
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
            stageALinearPerturbation signedSeedCoupledJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_coupled_rejected_cell_stage_a_excluded ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
      Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
      H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
      completionBlockE H = seedBlockE
        ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      (1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l : Fin 4, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0) ∧
      (1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l : Fin 4, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :=
  @shared_seed_equations_of_signed_seed_blocks

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
      ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
        24 ≤ jt.val ∧ jt.val ≤ 39 ∧
        let U := unitaryRadianMatrix
          (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
          (SignedSeed.mixAngle jt)
          (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
          (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_stage_a_jacobian

/-- Concrete consumer of `actual_source_surviving_cells_via_stage_a_jacobian`
certifying that any actual source at the exact signed seed (`s = 0`) lands in
an unrejected mixing bin (`SignedSeed.rejectMixing jt = false`). -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))) :
    ∃ jt : Fin 64, SignedSeed.rejectMixing jt = false ∧ 24 ≤ jt.val ∧ jt.val ≤ 39 := by
  have hEnergy : (∑ _k : Fin 9, (0 : ℝ) ^ 2) ≤ (1 / 32 : ℝ) ^ 2 := by norm_num
  obtain ⟨_ja, jt, _jb, _jc, h24, h39, _hDist⟩ :=
    actual_source_surviving_cells_via_stage_a_jacobian
      H (fun _ => 0) hFlat hColumn hRow hEnergy hE hB hC
  refine ⟨jt, ?_, h24, h39⟩
  exact decide_eq_false (by omega)

example :
    ∀ (w : Fin 4 → ℝ) (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9),
      (star (D i) * signedSeedFourModeJSeed w k i).re =
        ∑ r : Fin 4, (w r * (D i).re) *
          stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs r k :=
  @signedSeedFourModeJSeed_align

example :
    ∀ (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 : ℝ) (r : Fin 4),
      -∑ i : Fin 16,
          signedSeedBinFlatWeights j i *
            (w r * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -w r :=
  @signedSeedBinFlatWeights_sum_fourMode

example :
    ∀ (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9),
      (Fin.append (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) ᵥ*
          signedSeedFourModeStageAJacobian w A0 T0 B0 G0)
        (Fin.castAdd 4 k) = 0 :=
  @signedSeedFourModeStageAJacobian_vecMul_seed

example :
    ∀ (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9),
      (Fin.append signedSeedTwoModeWeights (signedSeedBinFlatWeights j) ᵥ*
          signedSeedTwoModeStageAJacobian A0 T0 B0 G0)
        (Fin.castAdd 4 k) = 0 :=
  @signedSeedTwoModeStageAJacobian_vecMul_seed

example :
    ∀ (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs Er : ℝ),
      stageARemainderSupport D signedSeedTwoModeWeights y Rs Er =
        (3 / 2) * Rs ^ 2 + stageARemainderSupport D (fun _ => 0) y Rs Er :=
  @signedSeedTwoModeStageAJacobian_remainderSupport

example :
    ∀ (j : Fin 64),
      SignedSeed.rejectMixing j = true →
      ∀ (A0 B0 G0 Rs h Er z2 : ℝ),
        0 ≤ Rs →
        Rs ≤ 1 / 32 →
        0 ≤ h →
        h ≤ Real.pi / 256 →
        0 ≤ Er →
        Er ≤ 1 / 8 →
        z2 ≤ (1 / 8) ^ 2 →
        stageALinearSupport
            (signedSeedTwoModeStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
            signedSeedTwoModeWeights (signedSeedBinFlatWeights j) Rs h +
          stageARemainderSupport
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            signedSeedTwoModeWeights (signedSeedBinFlatWeights j) Rs Er +
          1 * z2 / 2 + 287 / 6144 ≤
        stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
          (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
          signedSeedTwoModeWeights (signedSeedBinFlatWeights j) :=
  @signedSeedTwoModeStageAJacobian_rejected_margin_positive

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
              stageALinearPerturbation signedSeedTwoModeJSeed
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_two_mode_rejected_cell_stage_a_excluded

/-- Concrete non-vacuous simultaneous 2-mode (`b` and `c` `--` modes) cell exclusion
at small-mixing slice `j = 0` (`x = ![-3/2, 0, -3/2, 0]`, `Rs = 1/32`, `h = π/256`). -/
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
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0 i -
            stageALinearPerturbation signedSeedTwoModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_two_mode_rejected_cell_stage_a_excluded ⟨0, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-- Concrete non-vacuous simultaneous 2-mode (`b` and `c` `--` modes) cell exclusion
at large-mixing slice `j = 63` (`x = ![-3/2, 0, -3/2, 0]`, `Rs = 1/32`, `h = π/256`). -/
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
            stageALinearPerturbation signedSeedTwoModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_two_mode_rejected_cell_stage_a_excluded ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16),
      stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i =
        (((3 / 2 : ℝ) *
          stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 : ℝ) : ℂ) :=
  @stageALinearPerturbation_coupled_zero

example :
    ∀ (s : Fin 9 → ℝ),
      (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
      stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 ^ 2 ≤
        (1 / 2048 : ℝ) ^ 2 :=
  @signedSeed_stageASeedLinear_zero_sq_le

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ),
      (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
      (∑ i : Fin 16,
        Complex.normSq
          (stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i)) ≤
        (3 / 1024 : ℝ) ^ 2 :=
  @sum_normSq_stageALinearPerturbation_coupled_le

example :
    ∀ (Rs A : ℝ),
      0 ≤ Rs →
      Rs ≤ 1 / 32 →
      0 ≤ A →
      A ≤ 2 →
      SignedSeed.budget Rs A ≤ 61 / 512 :=
  @signedSeed_budget_le_61_div_512

example :
    ∀ (u v : ℂ),
      Complex.normSq (u - v) ≤
        (33 / 32 : ℝ) * Complex.normSq u + 33 * Complex.normSq v :=
  @normSq_sub_le_weighted

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
      ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
        24 ≤ jt.val ∧ jt.val ≤ 39 ∧
        let U := unitaryRadianMatrix
          (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
          (SignedSeed.mixAngle jt)
          (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
          (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_coupled_stage_a_jacobian

/-- Concrete consumer of `actual_source_surviving_cells_via_coupled_stage_a_jacobian`
certifying that any actual source in the closed signed-seed ball (`Rs = 1/32`) lands in
an unrejected mixing bin (`SignedSeed.rejectMixing jt = false`) via the coupled `--`
mode certificate (`x = ![-3/2, 0, 0, 0]`). -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ jt : Fin 64, SignedSeed.rejectMixing jt = false ∧ 24 ≤ jt.val ∧ jt.val ≤ 39 := by
  obtain ⟨_ja, jt, _jb, _jc, h24, h39, _hDist⟩ :=
    actual_source_surviving_cells_via_coupled_stage_a_jacobian
      H s hFlat hColumn hRow hEnergy hE hB hC
  refine ⟨jt, ?_, h24, h39⟩
  exact decide_eq_false (by omega)

example :
    ∀ (s : Fin 9 → ℝ),
      (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
      ∀ r : Fin 4,
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r ^ 2 ≤
          (1 / 2048 : ℝ) ^ 2 :=
  @signedSeed_stageASeedLinear_sq_le

example :
    ∀ (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16),
      stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i =
        ((∑ r : Fin 4, w r *
          stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r : ℝ) : ℂ) :=
  @stageALinearPerturbation_fourMode_zero

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16),
      stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i =
        (((3 / 2 : ℝ) *
            stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 +
          (3 / 2 : ℝ) *
            stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 2 : ℝ) : ℂ) :=
  @stageALinearPerturbation_twoMode_zero

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ),
      (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
      (∑ i : Fin 16,
        Complex.normSq
          (stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i)) ≤
        (3 / 512 : ℝ) ^ 2 :=
  @sum_normSq_stageALinearPerturbation_twoMode_le

example :
    ∀ (Rs A : ℝ),
      0 ≤ Rs →
      Rs ≤ 1 / 32 →
      0 ≤ A →
      A ≤ 2 →
      SignedSeed.budget Rs A ≤ 27 / 256 :=
  @signedSeed_budget_le_27_div_256

/-- Concrete evaluation of `signedSeed_budget_le_27_div_256` at `Rs = 1/32, A = 2`. -/
example : SignedSeed.budget (1 / 32) 2 ≤ 27 / 256 :=
  signedSeed_budget_le_27_div_256 (1 / 32) 2
    (by norm_num) (le_refl _) (by norm_num) (le_refl _)

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
      ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
        24 ≤ jt.val ∧ jt.val ≤ 39 ∧
        let U := unitaryRadianMatrix
          (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
          (SignedSeed.mixAngle jt)
          (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
          (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_two_mode_stage_a_jacobian

/-- Concrete consumer of `actual_source_surviving_cells_via_two_mode_stage_a_jacobian`
certifying that any actual source in the closed signed-seed ball (`Rs = 1/32`) lands in
an unrejected mixing bin (`SignedSeed.rejectMixing jt = false`) via the simultaneous
2-mode (`b` and `c` `--` modes) certificate (`x = ![-3/2, 0, -3/2, 0]`). -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ jt : Fin 64, SignedSeed.rejectMixing jt = false ∧ 24 ≤ jt.val ∧ jt.val ≤ 39 := by
  obtain ⟨_ja, jt, _jb, _jc, h24, h39, _hDist⟩ :=
    actual_source_surviving_cells_via_two_mode_stage_a_jacobian
      H s hFlat hColumn hRow hEnergy hE hB hC
  refine ⟨jt, ?_, h24, h39⟩
  exact decide_eq_false (by omega)

example :
    ∀ (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ),
      (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0 →
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0 →
      (∑ i : Fin 16,
        Complex.normSq
          (stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i)) ≤
        64 * (∑ r : Fin 4, w r ^ 2) * (1 / 2048 : ℝ) ^ 2 :=
  @sum_normSq_stageALinearPerturbation_fourMode_le

example :
    ∀ (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ),
      stageARemainderSupport D (fun r : Fin 4 => -w r) y Rs Er =
        (Rs ^ 2 / 2) *
          (Real.sqrt (w 0 ^ 2 + w 1 ^ 2) + Real.sqrt (w 2 ^ 2 + w 3 ^ 2)) +
        stageARemainderSupport D (fun _ => 0) y Rs Er :=
  @signedSeedFourModeStageAJacobian_remainderSupport

example :
    ∀ (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ),
      stageARemainderSupport D (fun r : Fin 4 => -w r) y Rs Er ≤
        (Rs ^ 2 / 2) * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er :=
  @signedSeedFourModeStageAJacobian_remainderSupport_le_l1

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, |w r|) ≤ 6 →
      ∀ (j : Fin 64),
        SignedSeed.rejectMixing j = true →
        ∀ (A0 B0 G0 Rs h Er z2 : ℝ),
          0 ≤ Rs →
          Rs ≤ 1 / 32 →
          0 ≤ h →
          h ≤ Real.pi / 256 →
          0 ≤ Er →
          Er ≤ 1 / 8 →
          z2 ≤ (1 / 8) ^ 2 →
          stageALinearSupport
              (signedSeedFourModeStageAJacobian w A0 (SignedSeed.mixAngle j) B0 G0)
              (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) Rs h +
            stageARemainderSupport
              (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
              (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) Rs Er +
            1 * z2 / 2 + 139 / 3072 ≤
          stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) :=
  @signedSeedFourModeStageAJacobian_rejected_margin_positive

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, |w r|) ≤ 6 →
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
                stageALinearPerturbation (signedSeedFourModeJSeed w)
                  (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
            (1 / 8 : ℝ) ^ 2 →
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (Dactual - SignedSeed.comparison
              (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
          ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_four_mode_rejected_cell_stage_a_excluded

/-- Concrete non-vacuous full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`) cell exclusion
at small-mixing slice `j = 0` (`Rs = 1/32`, `h = π/256`). -/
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
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0 i -
            stageALinearPerturbation
              (signedSeedFourModeJSeed ![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2])
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  have hwL1 : (∑ r : Fin 4, |![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] r|) ≤ 6 := by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact signed_seed_four_mode_rejected_cell_stage_a_excluded
    ![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] hwL1 ⟨0, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-- Concrete non-vacuous full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`) cell exclusion
at large-mixing slice `j = 63` (`Rs = 1/32`, `h = π/256`). -/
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
            stageALinearPerturbation
              (signedSeedFourModeJSeed ![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2])
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  have hwL1 : (∑ r : Fin 4, |![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] r|) ≤ 6 := by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact signed_seed_four_mode_rejected_cell_stage_a_excluded
    ![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] hwL1 ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (u v : ℂ),
      Complex.normSq (u - v) ≤
        (9 / 8 : ℝ) * Complex.normSq u + 9 * Complex.normSq v :=
  @normSq_sub_le_weighted_eight

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, |w r|) ≤ 6 →
      (∑ r : Fin 4, w r ^ 2) ≤ 9 →
      ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
        ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
          24 ≤ jt.val ∧ jt.val ≤ 39 ∧
          let U := unitaryRadianMatrix
            (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
            (SignedSeed.mixAngle jt)
            (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
            (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_four_mode_stage_a_jacobian

/-- Concrete consumer of `actual_source_surviving_cells_via_four_mode_stage_a_jacobian`
at the full 4-mode coupling `w = ![3/2, 3/2, 3/2, 3/2]` certifying that any actual
source in the closed signed-seed ball (`Rs = 1/32`) lands in an unrejected mixing
bin (`SignedSeed.rejectMixing jt = false`). -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ jt : Fin 64, SignedSeed.rejectMixing jt = false ∧ 24 ≤ jt.val ∧ jt.val ≤ 39 := by
  have hwL1 : (∑ r : Fin 4, |![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] r|) ≤ 6 := by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hwL2 : (∑ r : Fin 4, (![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] r) ^ 2) ≤ 9 := by
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨_ja, jt, _jb, _jc, h24, h39, _hDist⟩ :=
    actual_source_surviving_cells_via_four_mode_stage_a_jacobian
      ![(3 / 2 : ℝ), 3 / 2, 3 / 2, 3 / 2] hwL1 hwL2 H s hFlat hColumn hRow hEnergy hE hB hC
  refine ⟨jt, ?_, h24, h39⟩
  exact decide_eq_false (by omega)

example :
    (∑ r : Fin 4, |signedSeedFullFourModeRowWeights r|) = 6 :=
  @signedSeedFullFourModeRowWeights_l1_eq

example :
    (∑ r : Fin 4, signedSeedFullFourModeRowWeights r ^ 2) = 9 :=
  @signedSeedFullFourModeRowWeights_l2_eq

example :
    ∀ (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9),
      (Fin.append signedSeedFullFourModeSeedWeights (signedSeedBinFlatWeights j) ᵥ*
          signedSeedFullFourModeStageAJacobian A0 T0 B0 G0)
        (Fin.castAdd 4 k) = 0 :=
  @signedSeedFullFourModeStageAJacobian_vecMul_seed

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
              stageALinearPerturbation signedSeedFullFourModeJSeed
                (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
          (1 / 8 : ℝ) ^ 2 →
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8 →
        ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  @signed_seed_full_four_mode_rejected_cell_stage_a_excluded

/-- Concrete non-vacuous full 4-mode (`signedSeedFullFourModeJSeed`) cell exclusion
at small-mixing slice `j = 0` (`Rs = 1/32`, `h = π/256`). -/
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
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0 i -
            stageALinearPerturbation signedSeedFullFourModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨0, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_full_four_mode_rejected_cell_stage_a_excluded ⟨0, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-- Concrete non-vacuous full 4-mode (`signedSeedFullFourModeJSeed`) cell exclusion
at large-mixing slice `j = 63` (`Rs = 1/32`, `h = π/256`). -/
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
            stageALinearPerturbation signedSeedFullFourModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle ⟨63, by decide⟩) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_full_four_mode_rejected_cell_stage_a_excluded ⟨63, by decide⟩ (by decide)
    A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
      ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
        24 ≤ jt.val ∧ jt.val ≤ 39 ∧
        let U := unitaryRadianMatrix
          (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
          (SignedSeed.mixAngle jt)
          (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
          (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian

/-- Concrete consumer of `actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian`
certifying that any actual source in the closed signed-seed ball (`Rs = 1/32`) lands in
an unrejected mixing bin (`SignedSeed.rejectMixing jt = false`). -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ jt : Fin 64, SignedSeed.rejectMixing jt = false ∧ 24 ≤ jt.val ∧ jt.val ≤ 39 := by
  obtain ⟨_ja, jt, _jb, _jc, h24, h39, _hDist⟩ :=
    actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian
      H s hFlat hColumn hRow hEnergy hE hB hC
  refine ⟨jt, ?_, h24, h39⟩
  exact decide_eq_false (by omega)

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9),
      (star (D i) * generalFourModeJSeed a b c w k i).re =
        ∑ r : Fin 4, (w r * (D i).re) * stageASeedJacobianRow a b c r k :=
  @generalFourModeJSeed_align

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (D : Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (y : Fin 16 → ℝ) (k : Fin 9),
      (Fin.append
          (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y ᵥ*
        stageAJacobian a b c D (generalFourModeJSeed a b c w) Jtheta)
        (Fin.castAdd 4 k) = 0 :=
  @generalFourModeStageAJacobian_vecMul_seed

noncomputable example :
    (a : ℂ) → (b c : Fin 4 → ℂ) → (w : Fin 4 → ℝ) →
      (D : Fin 16 → ℂ) → (Jtheta : Fin 4 → Fin 16 → ℂ) →
      Matrix (Fin 20) (Fin 13) ℝ :=
  @generalFourModeStageAJacobian

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ) (k : Fin 9),
      (Fin.append (fun _ : Fin 4 => (0 : ℝ)) y ᵥ*
          stageAJacobian a b c D (fun _ _ => 0) Jtheta)
        (Fin.castAdd 4 k) = 0 :=
  @stageAJacobian_zero_vecMul_seed

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (D : Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (y : Fin 16 → ℝ) (Rs h : ℝ),
      stageALinearSupport
          (generalFourModeStageAJacobian a b c w D Jtheta)
          (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs h =
        stageALinearSupport
          (stageAJacobian a b c D (fun _ _ => 0) Jtheta)
          (fun _ => 0) y Rs h :=
  @generalFourModeStageAJacobian_linearSupport_eq

example :
    ∀ (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ),
      stageARemainderSupport D
          (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs Er ≤
        (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er :=
  @generalFourModeStageAJacobian_remainderSupport_le_l1

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ),
        stageAConstantDefect a b c D
            (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y =
          stageAConstantDefect a b c D (fun _ => 0) y :=
  @generalFourModeStageAJacobian_constantDefect_eq

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h Er m z2 : ℝ),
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
              stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @general_four_mode_stage_a_cell_excluded_of_uncoupled

/-- Concrete specialization of `generalFourModeStageAJacobian_constantDefect_eq` at the
signed seed center `(-1, SignedSeed.signs, SignedSeed.signs)` via
`signedSeed_stageASeedConstant_zero`. -/
example
    (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) :
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs D
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y =
      stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs D (fun _ => 0) y :=
  generalFourModeStageAJacobian_constantDefect_eq
    (-1) SignedSeed.signs SignedSeed.signs
    signedSeed_stageASeedConstant_zero D w y

example :
    ∀ (w : Fin 4 → ℝ),
      signedSeedFourModeJSeed w =
        generalFourModeJSeed (-1) SignedSeed.signs SignedSeed.signs w :=
  @signedSeedFourModeJSeed_eq_generalFourModeJSeed

example :
    ∀ (w : Fin 4 → ℝ) (A0 T0 B0 G0 : ℝ),
      signedSeedFourModeStageAJacobian w A0 T0 B0 G0 =
        generalFourModeStageAJacobian (-1) SignedSeed.signs SignedSeed.signs w
          (signedSeedComparisonFlat A0 T0 B0 G0)
          (signedSeedJTheta A0 T0 B0 G0) :=
  @signedSeedFourModeStageAJacobian_eq_generalFourModeStageAJacobian

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (s : Fin 9 → ℝ) (Rs : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        ∀ r : Fin 4,
          stageASeedLinear a b c s r ^ 2 ≤ (Rs ^ 2 / 2) ^ 2 :=
  @general_stageASeedLinear_sq_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16),
      stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i =
        ((∑ r : Fin 4, w r * stageASeedLinear a b c s r : ℝ) : ℂ) :=
  @stageALinearPerturbation_generalFourMode_zero

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16),
      stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i =
        ((∑ r : Fin 4, w r * stageASeedLinear a b c s r : ℝ) : ℂ) :=
  @stageALinearPerturbation_generalFourMode_zero_Jtheta

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16,
          Complex.normSq
            (stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤
          64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 :=
  @sum_normSq_generalFourModeJSeed_perturbation_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16,
          Complex.normSq
            (stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤
          64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 :=
  @sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le

/-- Concrete specialization of `sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le`
at `(-1, SignedSeed.signs, SignedSeed.signs)` and `Rs = 1 / 32`. -/
example
    (w : Fin 4 → ℝ) (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation (signedSeedFourModeJSeed w) (fun _ _ => 0) s theta i)) ≤
      64 * (∑ r : Fin 4, w r ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) ^ 2 := by
  rw [signedSeedFourModeJSeed_eq_generalFourModeJSeed]
  exact sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le
    (-1) SignedSeed.signs SignedSeed.signs
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    signedSeed_stageASeedConstant_zero w s theta (1 / 32)
    hSeed hExactX hExactY

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
      (y : Fin 16 → ℝ) (Rs h : ℝ),
      stageALinearSupport
        (stageAJacobian a b c D (fun _ _ => 0) (fun _ _ => 0))
        (fun _ => 0) y Rs h = 0 :=
  @stageALinearSupport_zero_jseed_zero_jtheta

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
      (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs h : ℝ),
      stageALinearSupport
          (generalFourModeStageAJacobian a b c w D (fun _ _ => 0))
          (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs h = 0 :=
  @generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs z2 : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        (∑ i : Fin 16,
          Complex.normSq
            (Dactual i - D i -
              stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤
          (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) :=
  @general_four_mode_zero_jtheta_remainder_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (Rs z2 : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        (∑ i : Fin 16,
          Complex.normSq
            (Dactual i - D i -
              stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤
          (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) :=
  @general_four_mode_theta_zero_remainder_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h Er m z2 : ℝ),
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
        (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @general_four_mode_zero_jtheta_cell_excluded

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (Rs h Er m z2 : ℝ),
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        0 ≤ h →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @general_four_mode_theta_zero_cell_excluded

/-- Concrete specialization of `generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero`
at the signed seed center `(-1, SignedSeed.signs, SignedSeed.signs)` and slice `0 : Fin 64`. -/
example
    (w : Fin 4 → ℝ) (A0 T0 B0 G0 Rs h : ℝ) :
    stageALinearSupport
        (generalFourModeStageAJacobian
          (-1) SignedSeed.signs SignedSeed.signs w
          (signedSeedComparisonFlat A0 T0 B0 G0) (fun _ _ => 0))
        (fun r : Fin 4 =>
          -(∑ i : Fin 16,
              signedSeedBinFlatWeights ⟨0, by decide⟩ i *
                (signedSeedComparisonFlat A0 T0 B0 G0 i).re) * w r)
        (signedSeedBinFlatWeights ⟨0, by decide⟩) Rs h = 0 :=
  generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero
    (-1) SignedSeed.signs SignedSeed.signs w
    (signedSeedComparisonFlat A0 T0 B0 G0)
    (signedSeedBinFlatWeights ⟨0, by decide⟩) Rs h

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      1 + a + (∑ j, b j) = 0 →
      1 + a + (∑ j, c j) = 0 →
      ∀ r : Fin 4,
        stageASeedConstant a b c r = 0 :=
  @stageASeedConstant_zero_of_exact_center

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ),
      Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
      H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
      completionBlockE H = seedBlockE
        (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
      completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
      completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
      (1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l : Fin 4, b l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0) ∧
      (1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l : Fin 4, c l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :=
  @shared_seed_equations_of_general_seed_blocks

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ),
      1 + a + (∑ j, b j) = 0 →
      1 + a + (∑ j, c j) = 0 →
      ∀ (w : Fin 4 → ℝ) (D : Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h Er m z2 : ℝ),
        (∀ i j, Complex.normSq (H i j) = 1) →
        Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        (∀ k : Fin 4, |theta k| ≤ h) →
        completionBlockE H = seedBlockE
          (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
        completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
        completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) :=
  @general_four_mode_actual_source_zero_jtheta_cell_excluded

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ),
      1 + a + (∑ j, b j) = 0 →
      1 + a + (∑ j, c j) = 0 →
      ∀ (w : Fin 4 → ℝ) (D : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (Rs h Er m z2 : ℝ),
        (∀ i j, Complex.normSq (H i j) = 1) →
        Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        0 ≤ h →
        completionBlockE H = seedBlockE
          (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
        completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
        completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) :=
  @general_four_mode_actual_source_theta_zero_cell_excluded

/-- Concrete specialization of `stageASeedConstant_zero_of_exact_center` to
`(-1, SignedSeed.signs, SignedSeed.signs)`. -/
example (r : Fin 4) :
    stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs r = 0 := by
  have hSum : (1 : ℂ) + (-1 : ℂ) + (∑ j, SignedSeed.signs j) = 0 := by
    rw [SignedSeed.signs_sum]
    ring
  exact stageASeedConstant_zero_of_exact_center
    (-1) SignedSeed.signs SignedSeed.signs hSum hSum r

example :
    ∀ (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
      (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16),
      stageALinearPerturbation Jseed Jtheta s theta i =
        stageALinearPerturbation Jseed (fun _ _ => 0) s theta i +
          (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i) :=
  @stageALinearPerturbation_eq_add_zero_Jtheta

example :
    ∀ (u v w : ℂ),
      Complex.normSq (u - (v + w)) ≤
        (9 / 8 : ℝ) * Complex.normSq u + 18 * Complex.normSq v + 18 * Complex.normSq w :=
  @normSq_sub_add_le_weighted_eight

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs z2 zTheta2 : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2 →
        (∑ i : Fin 16,
          Complex.normSq
            (Dactual i - D i -
              stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤
          (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 :=
  @general_four_mode_full_remainder_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs h Er m z2 zTheta2 : ℝ),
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
        (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2 →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 ≤
          Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @general_four_mode_full_cell_excluded

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ),
      1 + a + (∑ j, b j) = 0 →
      1 + a + (∑ j, c j) = 0 →
      ∀ (w : Fin 4 → ℝ) (D : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs h Er m z2 zTheta2 : ℝ),
        (∀ i j, Complex.normSq (H i j) = 1) →
        Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        (∀ k : Fin 4, |theta k| ≤ h) →
        completionBlockE H = seedBlockE
          (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
        completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
        completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
        (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2 →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 ≤
          Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) :=
  @general_four_mode_actual_source_full_cell_excluded

/-- Concrete evaluation of `normSq_sub_add_le_weighted_eight` at `(1, 0, 0)`. -/
example :
    Complex.normSq ((1 : ℂ) - ((0 : ℂ) + (0 : ℂ))) ≤
      (9 / 8 : ℝ) * Complex.normSq (1 : ℂ) +
        18 * Complex.normSq (0 : ℂ) +
        18 * Complex.normSq (0 : ℂ) :=
  normSq_sub_add_le_weighted_eight 1 0 0

example :
    ∀ (u : Fin 4 → ℂ),
      Complex.normSq (∑ k : Fin 4, u k) ≤ 4 * ∑ k : Fin 4, Complex.normSq (u k) :=
  @normSq_sum_fin4_le

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (theta : Fin 4 → ℝ) (h : ℝ),
      0 ≤ h →
      (∀ k : Fin 4, |theta k| ≤ h) →
      ∀ (i : Fin 16),
        Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i) ≤
          4 * h ^ 2 * ∑ k : Fin 4, Complex.normSq (Jtheta k i) :=
  @normSq_sum_theta_Jtheta_le

example :
    ∀ (Jtheta : Fin 4 → Fin 16 → ℂ) (theta : Fin 4 → ℝ) (h : ℝ),
      0 ≤ h →
      (∀ k : Fin 4, |theta k| ≤ h) →
      (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤
        4 * h ^ 2 * ∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i) :=
  @sum_normSq_theta_Jtheta_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      Complex.normSq a = 1 →
      (∀ j, Complex.normSq (b j) = 1) →
      (∀ j, Complex.normSq (c j) = 1) →
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs h z2 JFrob2 : ℝ),
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        0 ≤ h →
        (∀ k : Fin 4, |theta k| ≤ h) →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2 →
        (∑ i : Fin 16,
          Complex.normSq
            (Dactual i - D i -
              stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤
          (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
            72 * h ^ 2 * JFrob2 :=
  @general_four_mode_box_remainder_le

example :
    ∀ (a : ℂ) (b c : Fin 4 → ℂ),
      (∀ r : Fin 4, stageASeedConstant a b c r = 0) →
      ∀ (w : Fin 4 → ℝ) (D Dactual : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs h Er m z2 JFrob2 : ℝ),
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        0 ≤ h →
        (∀ k : Fin 4, |theta k| ≤ h) →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, b j * Complex.exp
            (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
        1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
          (∑ j, c j * Complex.exp
            (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
        (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2 →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
          72 * h ^ 2 * JFrob2 ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2 →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) :=
  @general_four_mode_box_cell_excluded

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ),
      1 + a + (∑ j, b j) = 0 →
      1 + a + (∑ j, c j) = 0 →
      ∀ (w : Fin 4 → ℝ) (D : Fin 16 → ℂ)
        (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ)
        (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
        (Rs h Er m z2 JFrob2 : ℝ),
        (∀ i j, Complex.normSq (H i j) = 1) →
        Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
        Complex.normSq a = 1 →
        (∀ j, Complex.normSq (b j) = 1) →
        (∀ j, Complex.normSq (c j) = 1) →
        0 ≤ Rs →
        (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 →
        0 ≤ h →
        (∀ k : Fin 4, |theta k| ≤ h) →
        completionBlockE H = seedBlockE
          (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
        completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
          Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
        completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
          Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
        (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2 →
        0 ≤ Er →
        (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
          72 * h ^ 2 * JFrob2 ≤ Er ^ 2 →
        0 ≤ m →
        (∀ i : Fin 16, -y i ≤ m) →
        stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
          ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
            stageARemainderSupport D (fun _ => 0) y Rs Er) +
          m * z2 / 2 <
          stageAConstantDefect a b c D (fun _ => 0) y →
        ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) :=
  @general_four_mode_actual_source_box_cell_excluded

/-- Concrete evaluation of `normSq_sum_fin4_le` on the constant unit vector `fun _ => 1`. -/
example :
    Complex.normSq (∑ _k : Fin 4, (1 : ℂ)) ≤
      4 * ∑ _k : Fin 4, Complex.normSq (1 : ℂ) :=
  normSq_sum_fin4_le (fun _ => 1)

example :
    Complex.normSq (-1 : ℂ) = 1 :=
  @signedSeed_center_normSq_a0

example :
    ∀ (j : Fin 4), Complex.normSq (SignedSeed.signs j) = 1 :=
  @signedSeed_center_normSq_b0

example :
    ∀ (j : Fin 4), Complex.normSq (SignedSeed.signs j) = 1 :=
  @signedSeed_center_normSq_c0

example :
    (1 : ℂ) + (-1 : ℂ) + (∑ j : Fin 4, SignedSeed.signs j) = 0 :=
  @signedSeed_center_sum_x

example :
    (1 : ℂ) + (-1 : ℂ) + (∑ j : Fin 4, SignedSeed.signs j) = 0 :=
  @signedSeed_center_sum_y

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, w r ^ 2) ≤ 9 →
      (9 / 8 : ℝ) * (27 / 256 : ℝ) ^ 2 +
        18 * (64 * (∑ r : Fin 4, w r ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) ^ 2) +
        72 * (Real.pi / 256) ^ 2 * 0 ≤ (1 / 8 : ℝ) ^ 2 :=
  @signedSeed_box_zero_jtheta_remainder_sq_le

/-- Concrete specialization of `signedSeed_box_zero_jtheta_remainder_sq_le` at `signedSeedFullFourModeRowWeights`. -/
example :
    (9 / 8 : ℝ) * (27 / 256 : ℝ) ^ 2 +
      18 * (64 * (∑ r : Fin 4, signedSeedFullFourModeRowWeights r ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) ^ 2) +
      72 * (Real.pi / 256) ^ 2 * 0 ≤ (1 / 8 : ℝ) ^ 2 :=
  signedSeed_box_zero_jtheta_remainder_sq_le
    signedSeedFullFourModeRowWeights
    (by rw [signedSeedFullFourModeRowWeights_l2_eq])

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, |w r|) ≤ 6 →
      (∑ r : Fin 4, w r ^ 2) ≤ 9 →
      ∀ (j : Fin 64),
        SignedSeed.rejectMixing j = true →
        ∀ (A0 B0 G0 : ℝ) (H : Matrix (Fin 6) (Fin 6) ℂ)
          (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ),
          (∀ r col, Complex.normSq (H r col) = 1) →
          Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
          H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
          (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2 →
          (∀ k : Fin 4, |theta k| ≤ Real.pi / 256) →
          completionBlockE H = seedBlockE
            ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) →
          completionBlockB H = seedBlockB (fun l : Fin 4 => SignedSeed.signs l *
            Complex.exp (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) →
          completionBlockC H = seedBlockC (fun l : Fin 4 => SignedSeed.signs l *
            Complex.exp (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) →
          ¬ ((∑ i : Fin 16,
              Complex.normSq
                (flattenMatrix4 (completionBlockD H) i -
                  signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
              (27 / 256 : ℝ) ^ 2) :=
  @signed_seed_actual_source_four_mode_box_cell_excluded

example :
    ∀ (w : Fin 4 → ℝ),
      (∑ r : Fin 4, |w r|) ≤ 6 →
      (∑ r : Fin 4, w r ^ 2) ≤ 9 →
      ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
        ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
          24 ≤ jt.val ∧ jt.val ≤ 39 ∧
          let U := unitaryRadianMatrix
            (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
            (SignedSeed.mixAngle jt)
            (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
            (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_general_box_stage_a_jacobian

example :
    ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ),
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
      ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
        24 ≤ jt.val ∧ jt.val ≤ 39 ∧
        let U := unitaryRadianMatrix
          (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
          (SignedSeed.mixAngle jt)
          (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
          (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  @actual_source_surviving_cells_via_general_box_full_four_mode_stage_a_jacobian

#print axioms stage_a_seed_equations_from_shared
#print axioms stage_a_seed_remainder_bound
#print axioms stageAJacobian_mulVec_seed
#print axioms stageAJacobian_mulVec_flat
#print axioms stageAJacobian_dotProduct_mulVec
#print axioms stageAJacobian_seed_row_cancellation
#print axioms stageAJacobian_four_row_cancellation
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
#print axioms signedSeedCoupledJSeed_align
#print axioms signedSeedCoupledStageAJacobian_vecMul_seed
#print axioms signedSeedCoupledStageAJacobian_remainderSupport
#print axioms signedSeedCoupledStageAJacobian_rejected_margin_positive
#print axioms signed_seed_coupled_rejected_cell_stage_a_excluded
#print axioms signedSeedFourModeJSeed_align
#print axioms signedSeedBinFlatWeights_sum_fourMode
#print axioms signedSeedFourModeStageAJacobian_vecMul_seed
#print axioms signedSeedTwoModeStageAJacobian_vecMul_seed
#print axioms signedSeedTwoModeStageAJacobian_remainderSupport
#print axioms signedSeedTwoModeStageAJacobian_rejected_margin_positive
#print axioms signed_seed_two_mode_rejected_cell_stage_a_excluded
#print axioms shared_seed_equations_of_signed_seed_blocks
#print axioms actual_source_surviving_cells_via_stage_a_jacobian
#print axioms stageALinearPerturbation_coupled_zero
#print axioms signedSeed_stageASeedLinear_zero_sq_le
#print axioms sum_normSq_stageALinearPerturbation_coupled_le
#print axioms signedSeed_budget_le_61_div_512
#print axioms normSq_sub_le_weighted
#print axioms actual_source_surviving_cells_via_coupled_stage_a_jacobian
#print axioms signedSeed_stageASeedLinear_sq_le
#print axioms stageALinearPerturbation_fourMode_zero
#print axioms stageALinearPerturbation_twoMode_zero
#print axioms sum_normSq_stageALinearPerturbation_twoMode_le
#print axioms signedSeed_budget_le_27_div_256
#print axioms actual_source_surviving_cells_via_two_mode_stage_a_jacobian
#print axioms sum_normSq_stageALinearPerturbation_fourMode_le
#print axioms signedSeedFourModeStageAJacobian_remainderSupport
#print axioms signedSeedFourModeStageAJacobian_remainderSupport_le_l1
#print axioms signedSeedFourModeStageAJacobian_rejected_margin_positive
#print axioms signed_seed_four_mode_rejected_cell_stage_a_excluded
#print axioms normSq_sub_le_weighted_eight
#print axioms actual_source_surviving_cells_via_four_mode_stage_a_jacobian
#print axioms signedSeedFullFourModeRowWeights_l1_eq
#print axioms signedSeedFullFourModeRowWeights_l2_eq
#print axioms signedSeedFullFourModeStageAJacobian_vecMul_seed
#print axioms signed_seed_full_four_mode_rejected_cell_stage_a_excluded
#print axioms actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian
#print axioms generalFourModeJSeed_align
#print axioms generalFourModeStageAJacobian_vecMul_seed
#print axioms generalFourModeStageAJacobian
#print axioms stageAJacobian_zero_vecMul_seed
#print axioms generalFourModeStageAJacobian_linearSupport_eq
#print axioms generalFourModeStageAJacobian_remainderSupport_le_l1
#print axioms generalFourModeStageAJacobian_constantDefect_eq
#print axioms general_four_mode_stage_a_cell_excluded_of_uncoupled
#print axioms signedSeedFourModeJSeed_eq_generalFourModeJSeed
#print axioms signedSeedFourModeStageAJacobian_eq_generalFourModeStageAJacobian
#print axioms general_stageASeedLinear_sq_le
#print axioms stageALinearPerturbation_generalFourMode_zero
#print axioms stageALinearPerturbation_generalFourMode_zero_Jtheta
#print axioms sum_normSq_generalFourModeJSeed_perturbation_le
#print axioms sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le
#print axioms stageALinearSupport_zero_jseed_zero_jtheta
#print axioms generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero
#print axioms general_four_mode_zero_jtheta_remainder_le
#print axioms general_four_mode_theta_zero_remainder_le
#print axioms general_four_mode_zero_jtheta_cell_excluded
#print axioms general_four_mode_theta_zero_cell_excluded
#print axioms stageASeedConstant_zero_of_exact_center
#print axioms shared_seed_equations_of_general_seed_blocks
#print axioms general_four_mode_actual_source_zero_jtheta_cell_excluded
#print axioms general_four_mode_actual_source_theta_zero_cell_excluded
#print axioms stageALinearPerturbation_eq_add_zero_Jtheta
#print axioms normSq_sub_add_le_weighted_eight
#print axioms general_four_mode_full_remainder_le
#print axioms general_four_mode_full_cell_excluded
#print axioms general_four_mode_actual_source_full_cell_excluded
#print axioms normSq_sum_fin4_le
#print axioms normSq_sum_theta_Jtheta_le
#print axioms sum_normSq_theta_Jtheta_le
#print axioms general_four_mode_box_remainder_le
#print axioms general_four_mode_box_cell_excluded
#print axioms general_four_mode_actual_source_box_cell_excluded
#print axioms signedSeed_center_normSq_a0
#print axioms signedSeed_center_normSq_b0
#print axioms signedSeed_center_normSq_c0
#print axioms signedSeed_center_sum_x
#print axioms signedSeed_center_sum_y
#print axioms signedSeed_box_zero_jtheta_remainder_sq_le
#print axioms signed_seed_actual_source_four_mode_box_cell_excluded
#print axioms actual_source_surviving_cells_via_general_box_stage_a_jacobian
#print axioms actual_source_surviving_cells_via_general_box_full_four_mode_stage_a_jacobian

end QuantumAlgorithm.OpenQuestions.MUB6.StageAConcreteJacobianTests
