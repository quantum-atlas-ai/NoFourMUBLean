import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockDisplacement
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.NormNum
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

private theorem seed_phase_unit_normSq (a : ℂ) (t : ℝ)
    (ha : Complex.normSq a = 1) :
    Complex.normSq (a * Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [Complex.normSq_mul, ha, one_mul, Complex.normSq_eq_norm_sq]
  simp only [Complex.norm_exp_I_mul_ofReal, one_pow]

private theorem seed_unit_frobenius_sq (u : ℂ) (hu : Complex.normSq u = 1) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE u) ^ 2 = 4 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  norm_num [seedBlockE, Fin.sum_univ_two, hu]

private theorem seed_unit_operator_cap (u : ℂ) (hu : Complex.normSq u = 1) :
    ‖seedBlockE u‖ ≤ 2 := by
  have hFrobCap : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE u) ≤ 2 := by
    apply (sq_le_sq₀
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (seedBlockE u))
      (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [seed_unit_frobenius_sq u hu]
    norm_num
  exact (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius
    (seedBlockE u)).trans hFrobCap

private theorem seed_phase_displacement_sq (a : ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (seedBlockE (a * Complex.exp (Complex.I * (s 0 : ℂ))) - seedBlockE a) ^ 2 ≤
        Rs ^ 2 := by
  let a' : ℂ := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' : Fin 4 → ℂ := fun j => (1 : ℂ) * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' : Fin 4 → ℂ := fun j => (1 : ℂ) * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
  let dE : Matrix (Fin 2) (Fin 2) ℂ := seedBlockE a' - seedBlockE a
  let dB : Matrix (Fin 2) (Fin 4) ℂ := seedBlockB b' - seedBlockB (fun _ => 1)
  let dC : Matrix (Fin 4) (Fin 2) ℂ := seedBlockC c' - seedBlockC (fun _ => 1)
  have hSeed :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2 ≤ ∑ k, s k ^ 2 :=
    seed_block_displacement_sq_bound a (fun _ => 1) (fun _ => 1) s ha
      (fun _ => by simp) (fun _ => by simp)
  have hBNonneg : 0 ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 :=
    sq_nonneg (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB)
  have hCNonneg : 0 ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2 :=
    sq_nonneg (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC)
  change QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 ≤ Rs ^ 2
  calc
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 ≤
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 :=
      le_add_of_nonneg_right hBNonneg
    _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2 :=
      le_add_of_nonneg_right hCNonneg
    _ ≤ ∑ k, s k ^ 2 := hSeed
    _ ≤ Rs ^ 2 := hEnergy

/-- The actual phased seed block obeys both the unit-entry ceiling and the
center-plus-radius operator bound for the shared nine-dimensional ball. -/
theorem seed_phase_operator_bound
    (a : ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1) (hRs : 0 ≤ Rs)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    ‖seedBlockE a'‖ ≤ min 2 (‖seedBlockE a‖ + Rs) := by
  let a' : ℂ := a * Complex.exp (Complex.I * (s 0 : ℂ))
  change ‖seedBlockE a'‖ ≤ min 2 (‖seedBlockE a‖ + Rs)
  have ha' : Complex.normSq a' = 1 := seed_phase_unit_normSq a (s 0) ha
  have hCap : ‖seedBlockE a'‖ ≤ 2 := seed_unit_operator_cap a' ha'
  have hDisplacementSq :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a' - seedBlockE a) ^ 2 ≤
        Rs ^ 2 := seed_phase_displacement_sq a s Rs ha hEnergy
  have hDisplacement :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a' - seedBlockE a) ≤ Rs :=
    (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg
      (seedBlockE a' - seedBlockE a)) hRs).mp hDisplacementSq
  have hOperatorDisplacement : ‖seedBlockE a' - seedBlockE a‖ ≤ Rs :=
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius
      (seedBlockE a' - seedBlockE a)).trans hDisplacement
  have hTriangle :
      ‖seedBlockE a'‖ ≤ ‖seedBlockE a‖ + ‖seedBlockE a' - seedBlockE a‖ :=
    norm_le_norm_add_norm_sub' (seedBlockE a') (seedBlockE a)
  have hRadius : ‖seedBlockE a'‖ ≤ ‖seedBlockE a‖ + Rs :=
    hTriangle.trans (add_le_add le_rfl hOperatorDisplacement)
  exact le_min hCap hRadius

end QuantumAlgorithm.OpenQuestions.MUB6
