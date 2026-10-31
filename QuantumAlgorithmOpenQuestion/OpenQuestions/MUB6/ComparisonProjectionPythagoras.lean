import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Tactic.NoncommRing
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The right projection split is orthogonal in Frobenius trace; the
remaining block then splits by the complementary left projections.
No commutation between the left and right projections is required. -/
theorem comparison_projection_pythagoras
    (Z P Q : Matrix (Fin 4) (Fin 4) ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P)
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    let ZB := Z * P
    let ZC := Q * Z * (1 - P)
    let ZK := (1 - Q) * Z * (1 - P)
    Z = ZB + ZC + ZK ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZB ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZC ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZK ^ 2 := by
  have hPc : (1 - P)ᴴ = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have hPc2 : (1 - P) * (1 - P) = 1 - P := by
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  have hQc : (1 - Q)ᴴ = 1 - Q := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ]
  have hQc2 : (1 - Q) * (1 - Q) = 1 - Q := by
    calc
      _ = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = _ := by rw [hQQ]; noncomm_ring
  have hPSum : P + (1 - P) = 1 := by noncomm_ring
  have hQSum : Q + (1 - Q) = 1 := by noncomm_ring
  have hRightTrace (R : Matrix (Fin 4) (Fin 4) ℂ)
      (hR : Rᴴ = R) (hRR : R * R = R) :
      Matrix.trace ((Z * R)ᴴ * (Z * R)) =
        Matrix.trace ((Zᴴ * Z) * R) := by
    calc
      _ = Matrix.trace (R * ((Zᴴ * Z) * R)) := by
        rw [Matrix.conjTranspose_mul, hR]
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((Zᴴ * Z) * R) * R) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Zᴴ * Z) * (R * R)) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hRR]
  have hRightTraceSum :
      Matrix.trace (Zᴴ * Z) =
        Matrix.trace ((Z * P)ᴴ * (Z * P)) +
          Matrix.trace ((Z * (1 - P))ᴴ * (Z * (1 - P))) := by
    rw [hRightTrace P hP hPP, hRightTrace (1 - P) hPc hPc2,
      ← Matrix.trace_add, ← Matrix.mul_add, hPSum, Matrix.mul_one]
  have hRightSplit :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * P) ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * (1 - P)) ^ 2 := by
    simp only [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq_trace]
    simpa only [Complex.add_re] using congrArg Complex.re hRightTraceSum
  let W := Z * (1 - P)
  have hLeftGram :
      (Q * W)ᴴ * (Q * W) + ((1 - Q) * W)ᴴ * ((1 - Q) * W) = Wᴴ * W := by
    calc
      _ = Wᴴ * (Q * Q + (1 - Q) * (1 - Q)) * W := by
        simp only [Matrix.conjTranspose_mul, hQ, hQc]
        noncomm_ring
      _ = _ := by
        rw [hQQ, hQc2, hQSum, Matrix.mul_one]
  have hLeftSplit :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius W ^ 2 =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Q * W) ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((1 - Q) * W) ^ 2 := by
    simp only [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq_trace]
    rw [← Complex.add_re, ← Matrix.trace_add, hLeftGram]
  constructor
  · noncomm_ring
  · have hCombined := hRightSplit
    rw [hLeftSplit] at hCombined
    simpa only [W, Matrix.mul_assoc, add_assoc] using hCombined

end QuantumAlgorithm.OpenQuestions.MUB6
