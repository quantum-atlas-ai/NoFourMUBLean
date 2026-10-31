import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFlatEnergy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Quantitative finite-center localization, exact comparisons, and limitations. No global MUB bound. -/
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed


noncomputable def vertexEntry (b : Bool) : ℂ :=
  if b then Complex.I*(r : ℂ) else -Complex.I*(r : ℂ)
noncomputable def vertex (b : Fin 2 → Fin 2 → Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => vertexEntry (b i j)

lemma real_rounding (y : ℝ) :
    (|y|-r)^2 ≤ 2*(y^2-1/2)^2 := by
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hy := abs_nonneg y
  have h : abs (abs y-r)*r ≤ |y^2-1/2| := by
    calc
      _ ≤ abs (abs y-r)*(|y|+r) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |y^2-1/2| := by
        rw [← abs_of_nonneg (show 0 ≤ |y|+r by positivity), ← abs_mul]
        congr 1
        nlinarith [r_sq, sq_abs y]
  have hh := sq_le_sq₀ (mul_nonneg (abs_nonneg (abs y-r)) hr) (abs_nonneg (y^2-1/2))
  have hs := hh.mpr h
  rw [mul_pow, sq_abs, r_sq, sq_abs] at hs
  nlinarith

lemma scalar_rounding (u : ℂ) (hq : Complex.normSq u ≤ 1) :
    ∃ b : Bool, Complex.normSq (u-vertexEntry b) ≤
      5*u.re^2 + 4*(Complex.normSq u-1/2)^2 := by
  have hy := real_rounding u.im
  have hx : u.re^2 ≤ 1 := by
    rw [Complex.normSq_apply] at hq
    nlinarith [sq_nonneg u.im]
  have hx4 : u.re^4 ≤ u.re^2 := by
    nlinarith [mul_nonneg (sq_nonneg u.re) (sub_nonneg.mpr hx)]
  have hpoly := sq_nonneg (Complex.normSq u-1/2+u.re^2)
  have hbound : u.re^2+(|u.im|-r)^2 ≤
      5*u.re^2+4*(Complex.normSq u-1/2)^2 := by
    rw [Complex.normSq_apply] at hpoly ⊢
    nlinarith
  by_cases hi : 0 ≤ u.im
  · refine ⟨true, ?_⟩
    simpa [vertexEntry, Complex.normSq_apply, r, abs_of_nonneg hi,
      Complex.mul_re, Complex.mul_im, pow_two] using hbound
  · refine ⟨false, ?_⟩
    have hn := le_of_not_ge hi
    simp [vertexEntry, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    rw [abs_of_nonpos hn, Complex.normSq_apply] at hbound
    nlinarith

/-- All four coefficients are rounded simultaneously; no independent roots. -/
theorem near_sixteen_vertices (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ i j, Complex.normSq (U i j) ≤ 1) :
    ∃ b : Fin 2 → Fin 2 → Bool,
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b)^2 ≤ flatEnergy (comparison U) := by
  choose b hb using fun i j => scalar_rounding (U i j) (hU i j)
  refine ⟨b, ?_⟩
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, comparison_energy_identity]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := hb i j
  change Complex.normSq (U i j-vertexEntry (b i j)) ≤ _
  nlinarith [sq_nonneg (U i j).re, sq_nonneg (Complex.normSq (U i j)-1/2)]



def goodSigns (b : Fin 2 → Fin 2 → Bool) : Bool :=
  (b 0 0 != b 0 1) != (b 1 0 != b 1 1)

lemma vertex_unitary_of_det_ne_zero (b : Fin 2 → Fin 2 → Bool)
    (hd : (vertex b).det ≠ 0) : vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hi : (Complex.I*(r : ℂ))^2 = -1/2 := by
    rw [mul_pow, Complex.I_sq, rC_sq]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    cases h00 : b 0 0 <;> cases h01 : b 0 1 <;>
    cases h10 : b 1 0 <;> cases h11 : b 1 1 <;>
    norm_num [vertex, vertexEntry, Matrix.det_fin_two, h00, h01, h10, h11,
      ← sq, hi] at hd <;>
    norm_num [vertex, vertexEntry, Matrix.mul_apply,
      Matrix.star_apply, Fin.sum_univ_two, h00, h01, h10, h11, ← sq, hi]

lemma unitary_entry_bound (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    Complex.normSq (U i j) ≤ 1 := by
  have h := entry_norm_bound_of_unitary hU i j
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg (U i j)]

lemma det_ne_zero_of_near_unitary (U S : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hDist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-S)<1) : S.det ≠ 0 := by
  have hGram : Uᴴ*U=1 := hU.1
  have hn : ‖Uᴴ‖=1 := by
    change ‖star U‖=1
    rw [norm_star, CStarRing.norm_of_mem_unitary hU]
  have hsmall : ‖1-Uᴴ*S‖<1 := by
    rw [← hGram, ← Matrix.mul_sub]
    calc
      ‖Uᴴ*(U-S)‖ ≤ ‖Uᴴ‖*‖U-S‖ := norm_mul_le _ _
      _ = ‖U-S‖ := by rw [hn, one_mul]
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-S) :=
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius _
      _ < 1 := hDist
  have hi : IsUnit (Uᴴ*S) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hsmall
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hi
  intro hz
  exact hd.ne_zero (by rw [Matrix.det_mul, hz, mul_zero])

/-- A small true-flat perturbation is covered by unitary sign vertices. -/
theorem near_unitary_vertices (A : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA : ∀ i j, Complex.normSq (A i j)=1)
    (hD : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-comparison U)≤z)
    (hz : (2+z)*z<1) :
    ∃ b : Fin 2 → Fin 2 → Bool, vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b) ≤ (2+z)*z := by
  obtain ⟨b,hb⟩ := near_sixteen_vertices U (unitary_entry_bound U hU)
  have he := flatEnergy_bound A (comparison U) z hA hD
  have hz0 : 0≤z := (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _).trans hD
  have hb' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-vertex b) ≤ (2+z)*z := by
    have hs := hb.trans he
    nlinarith [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (U-vertex b)]
  exact ⟨b,vertex_unitary_of_det_ne_zero b
    (det_ne_zero_of_near_unitary U (vertex b) hU (hb'.trans_lt hz)),hb'⟩

lemma goodSigns_of_unitary (b : Fin 2 → Fin 2 → Bool)
    (hU : vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ) : goodSigns b = true := by
  have hd := Matrix.det_ne_zero_of_left_inverse hU.1
  have hi : (Complex.I*(r : ℂ))^2 = -1/2 := by
    rw [mul_pow, Complex.I_sq, rC_sq]
    norm_num
  cases h00 : b 0 0 <;> cases h01 : b 0 1 <;>
    cases h10 : b 1 0 <;> cases h11 : b 1 1 <;>
    norm_num [vertex, vertexEntry, Matrix.det_fin_two, h00, h01, h10, h11,
      ← sq, hi] at hd <;> simp [goodSigns, h00, h01, h10, h11]

lemma eight_signs : (Finset.univ.filter
    (fun b : Fin 2 → Fin 2 → Bool => goodSigns b = true)).card = 8 := by decide



lemma vertex_entry_data (b : Bool) :
    Complex.normSq (vertexEntry b)=1/2 ∧ (vertexEntry b).re=0 := by
  cases b <;> simp [vertexEntry, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    <;> nlinarith [r_sq]

lemma flatEnergy_zero_iff (D : Matrix (Fin 4) (Fin 4) ℂ) :
    flatEnergy D=0 ↔ ∀ i j, Complex.normSq (D i j)=1 := by
  constructor
  · intro h i j
    have hj : (Complex.normSq (D i j)-1)^2 ≤
        ∑ k, (Complex.normSq (D i k)-1)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (Complex.normSq (D i k)-1)) (Finset.mem_univ j)
    have hi : (∑ k, (Complex.normSq (D i k)-1)^2) ≤ flatEnergy D :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg
        (fun k _ => sq_nonneg (Complex.normSq (D l k)-1)))
        (Finset.mem_univ i)
    rw [h] at hi
    nlinarith
  · intro h
    simp [flatEnergy,h]

lemma vertex_comparison_flat (b : Fin 2 → Fin 2 → Bool) :
    ∀ i j, Complex.normSq (comparison (vertex b) i j)=1 := by
  apply (flatEnergy_zero_iff _).mp
  rw [comparison_energy_identity]
  simp only [vertex, (vertex_entry_data _).1, (vertex_entry_data _).2]
  norm_num

/-- Exact flat unitary comparisons have no continuous parameters left. -/
theorem exact_flat_comparison_iff (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (∀ i j, Complex.normSq (comparison U i j)=1) ↔
      ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧ U=vertex b := by
  constructor
  · intro h
    obtain ⟨b,hb,hd⟩ := near_unitary_vertices (comparison U) U 0 hU h
      (by simp [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius]) (by norm_num)
    have hn : ‖U-vertex b‖ ≤ 0 := by
      simpa using (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius _).trans hd
    have he : U=vertex b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
    exact ⟨b,goodSigns_of_unitary b hb,he⟩
  · rintro ⟨b,_,rfl⟩
    exact vertex_comparison_flat b

/-- A phase configuration which passes the old entry-modulus mixing test
but is rigorously rejected by the correlated energy test. -/
noncomputable def realBalanced : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r : ℂ),(r : ℂ);-(r : ℂ),(r : ℂ)]
lemma realBalanced_energy : flatEnergy (comparison realBalanced)=12 := by
  rw [comparison_energy_identity]
  norm_num [realBalanced,Fin.sum_univ_succ,Complex.normSq_apply]
  nlinarith [r_sq]


end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
