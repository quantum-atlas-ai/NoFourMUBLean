import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockData
import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The three actual seed block displacements spend the nine phase energies
once each. The bound uses the global phase chord inequality. -/
theorem seed_block_displacement_sq_bound
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    let b' := fun j => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun j => c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a' - seedBlockE a) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b' - seedBlockB b) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c' - seedBlockC c) ^ 2 ≤
        ∑ k, s k ^ 2 := by
  have hPhase (p : ℂ) (hp : Complex.normSq p = 1) (t : ℝ) :
      Complex.normSq (p * Complex.exp (Complex.I * (t : ℂ)) - p) ≤ t ^ 2 := by
    rw [show p * Complex.exp (Complex.I * (t : ℂ)) - p =
      p * (Complex.exp (Complex.I * (t : ℂ)) - 1) by ring]
    rw [Complex.normSq_mul, hp, one_mul, Complex.normSq_eq_norm_sq]
    have hChord := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    have hSquared :=
      (sq_le_sq₀ (norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1))
        (norm_nonneg t)).mpr hChord
    simpa only [Real.norm_eq_abs, sq_abs] using hSquared
  have hE (u : ℂ) :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE u - seedBlockE a) ^ 2 =
        Complex.normSq (u - a) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
    simp [seedBlockE, Matrix.sub_apply, Fin.sum_univ_two]
  have hB (v : Fin 4 → ℂ) :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB v - seedBlockB b) ^ 2 =
        ∑ j, Complex.normSq (v j - b j) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, Fin.sum_univ_two]
    simp [seedBlockB, Matrix.sub_apply]
  have hC (v : Fin 4 → ℂ) :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC v - seedBlockC c) ^ 2 =
        ∑ j, Complex.normSq (v j - c j) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
    simp [seedBlockC, Matrix.sub_apply, Fin.sum_univ_two]
  have hBPhase :
      (∑ j : Fin 4, Complex.normSq
        (b j * Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ)) - b j)) ≤
      ∑ j : Fin 4, s (Fin.castAdd 4 j).succ ^ 2 := by
    exact Finset.sum_le_sum fun j _ => hPhase (b j) (hb j) _
  have hCPhase :
      (∑ j : Fin 4, Complex.normSq
        (c j * Complex.exp (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ)) - c j)) ≤
      ∑ j : Fin 4, s (Fin.natAdd 4 j).succ ^ 2 := by
    exact Finset.sum_le_sum fun j _ => hPhase (c j) (hc j) _
  have hDecomp :
      (∑ k : Fin 9, s k ^ 2) =
        s 0 ^ 2 +
          (∑ j : Fin 4, s (Fin.castAdd 4 j).succ ^ 2) +
          (∑ j : Fin 4, s (Fin.natAdd 4 j).succ ^ 2) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_add (a := 4) (b := 4)]
    ring
  dsimp only
  rw [hE, hB, hC, hDecomp]
  exact add_le_add (add_le_add (hPhase a ha (s 0)) hBPhase) hCPhase

end QuantumAlgorithm.OpenQuestions.MUB6
