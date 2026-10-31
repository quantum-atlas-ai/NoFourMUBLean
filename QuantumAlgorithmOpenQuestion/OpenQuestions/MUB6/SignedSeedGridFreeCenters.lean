import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreePolar
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSharpRounding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

private theorem small_energy_near_signs
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hE : flatEnergy (comparison U) ≤ 1/8) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b)^2 ≤
        flatEnergy (comparison U)/5 := by
  let e : Fin 2 → Fin 2 → ℝ := fun i j =>
    9*(Complex.normSq (U i j)-1/2)^2+6*(U i j).re^2
  have htotal : (∑ i,∑ j,e i j) ≤ 1/8 := by
    simpa only [e,comparison_energy_identity] using hE
  have heij (i j : Fin 2) : e i j ≤ 1/8 := by
    have hj : e i j ≤ ∑ k, e i k :=
      Finset.single_le_sum (fun k _ => by dsimp [e]; positivity)
        (Finset.mem_univ j)
    have hi : (∑ k,e i k) ≤ ∑ l,∑ k,e l k :=
      Finset.single_le_sum (fun l _ =>
        Finset.sum_nonneg (fun k _ => by dsimp [e]; positivity))
        (Finset.mem_univ i)
    exact (hj.trans hi).trans htotal
  choose b hb using fun i j =>
    sharp_scalar_rounding (U i j) (heij i j)
  have hsum : (∑ i,∑ j,
      5*Complex.normSq (U i j-vertexEntry (b i j))) ≤
      ∑ i,∑ j,e i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hb i j
  have hsum5 : 5*QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b)^2 ≤
      flatEnergy (comparison U) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,comparison_energy_identity]
    simpa only [Finset.mul_sum, vertex, e] using hsum
  have hdistSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b)^2 ≤
      flatEnergy (comparison U)/5 := by linarith
  have hdist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b)<1 := by
    nlinarith [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (U-vertex b)]
  have hbunit : vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    vertex_unitary_of_det_ne_zero b
      (det_ne_zero_of_near_unitary U (vertex b) hU hdist)
  exact ⟨b,goodSigns_of_unitary b hbunit,hbunit,hdistSq⟩

/-- Grid-free coverage of a genuine positive-width signed seed:
every exact source block lies in a *strict 1/4 Frobenius ball* around
one of the eight fixed comparison matrices.  This is only a
completion-cover lemma, not four-basis exclusion. -/
theorem actual_source_grid_free_eight_centers
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j)=1)
    (hColumn : Hᴴ*H=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H*Hᴴ=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k,s k^2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H-comparison (vertex b)) < 1/4 := by
  obtain ⟨V,hV,hDist⟩ :=
    grid_free_polar_close H s hColumn hRow hEnergy hE hB hC
  have hFlatD : ∀ i j,Complex.normSq (completionBlockD H i j)=1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hEbound : flatEnergy (comparison V) ≤
      (33/16 : ℝ)^2*(1/16 : ℝ)^2 := by
    simpa only [show (2+(1/16 : ℝ))=33/16 by norm_num] using
      flatEnergy_bound (completionBlockD H) (comparison V) (1/16)
        hFlatD hDist.le
  have hSmall : flatEnergy (comparison V) ≤1/8 :=
    hEbound.trans (by norm_num)
  obtain ⟨b,hgood,hunit,hcloseSq⟩ :=
    small_energy_near_signs V hV hSmall
  have hclose : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V-vertex b)<1/17 := by
    have hn := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (V-vertex b)
    have hnum : (33/16 : ℝ)^2*(1/16 : ℝ)^2/5 <(1/17 : ℝ)^2 := by
      norm_num
    nlinarith [hcloseSq,hEbound,hnum]
  have hroot : Real.sqrt 6 ≤5/2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sqrt_nonneg 6]
  have hcomp : Real.sqrt 6*QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V-vertex b) ≤
      (5/34 : ℝ) := by
    calc
      _ ≤ Real.sqrt 6*(1/17) :=
        mul_le_mul_of_nonneg_left hclose.le (Real.sqrt_nonneg 6)
      _ ≤ (5/2 : ℝ)*(1/17) :=
        mul_le_mul_of_nonneg_right hroot (by norm_num)
      _ = _ := by ring
  have heq : completionBlockD H-comparison (vertex b) =
      (completionBlockD H-comparison V)+
        (comparison V-comparison (vertex b)) := by abel
  have htri : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H-comparison (vertex b)) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison V)+
        Real.sqrt 6*QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V-vertex b) := by
    rw [heq]
    calc
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison V)+
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (comparison V-comparison (vertex b)) :=
        QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound _ _
      _ = _ := by rw [comparison_distance]
  refine ⟨b,hgood,hunit,?_⟩
  linarith [htri,hDist,hcomp]

end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
