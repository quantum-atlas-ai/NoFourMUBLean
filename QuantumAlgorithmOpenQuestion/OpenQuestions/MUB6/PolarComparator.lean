import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.PolarScalar
import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- A positive trace-bounded deficit yields an actual unitary polar comparator.
The error uses the explicit entrywise Frobenius norm, rather than an implicit
matrix norm. This is the spectral part of the Stage A completion comparison. -/
theorem polar_deficit_comparator
    (Y : Matrix (Fin 2) (Fin 2) ℂ) {a q : ℝ}
    (ha : 0 < a)
    (hPSD : (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef)
    (htrace : (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re ≤ q)
    (hqa : q < a) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt a • V) ≤
        q / (Real.sqrt a + Real.sqrt (a - q)) := by
  let Δ : Matrix (Fin 2) (Fin 2) ℂ := a • 1 - Yᴴ * Y
  have hΔ : Δ.PosSemidef := hPSD
  let ell : Fin 2 → ℝ := hΔ.1.eigenvalues
  let W : Matrix (Fin 2) (Fin 2) ℂ := hΔ.1.eigenvectorUnitary
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    hΔ.1.eigenvectorUnitary.property
  have hWW : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hW.1
  have hWWh : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hW.2
  have hell (i : Fin 2) : 0 ≤ ell i := hΔ.eigenvalues_nonneg i
  have htr : Δ.trace.re = ell 0 + ell 1 := by
    have ht := congrArg Complex.re hΔ.1.trace_eq_sum_eigenvalues
    simpa only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re] using ht
  have hsum : ell 0 + ell 1 ≤ q := by
    rw [← htr]
    exact htrace
  have hq : 0 ≤ q := by linarith [hell 0, hell 1]
  have hellq (i : Fin 2) : ell i ≤ q := by
    fin_cases i
    · change ell 0 ≤ q
      linarith [hell 1]
    · change ell 1 ≤ q
      linarith [hell 0]
  have hapos (i : Fin 2) : 0 < a - ell i := by linarith [hellq i]
  have hdiag : Wᴴ * Δ * W =
      Matrix.diagonal (fun i => (ell i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply,
      Matrix.star_eq_conjTranspose, Function.comp_apply] using
      hΔ.1.conjStarAlgAut_star_eigenvectorUnitary
  have hcompress : a • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Wᴴ * (Yᴴ * Y) * W = Matrix.diagonal (fun i => (ell i : ℂ)) := by
    calc
      _ = Wᴴ * Δ * W := by
        dsimp only [Δ]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, hWW]
      _ = _ := hdiag
  have hgram : Wᴴ * (Yᴴ * Y) * W =
      Matrix.diagonal (fun i => ((a - ell i : ℝ) : ℂ)) := by
    calc
      _ = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          Matrix.diagonal (fun i => (ell i : ℂ)) := by
        apply (eq_sub_iff_add_eq).2
        simpa only [add_comm] using (sub_eq_iff_eq_add.mp hcompress).symm
      _ = _ := by
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.smul_apply, Complex.real_smul, hij]
  let s : Fin 2 → ℝ := fun i => Real.sqrt (a - ell i)
  have hspos (i : Fin 2) : 0 < s i := Real.sqrt_pos.2 (hapos i)
  have hsne (i : Fin 2) : (s i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hspos i))
  have hssq (i : Fin 2) : s i ^ 2 = a - ell i :=
    Real.sq_sqrt (hapos i).le
  have hgram_s : (Y * W)ᴴ * (Y * W) =
      Matrix.diagonal (fun i => (s i : ℂ) ^ 2) := by
    calc
      _ = Wᴴ * (Yᴴ * Y) * W := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => ((a - ell i : ℝ) : ℂ)) := hgram
      _ = _ := by
        congr 1
        funext i
        calc
          ((a - ell i : ℝ) : ℂ) = ((s i ^ 2 : ℝ) : ℂ) :=
            congrArg Complex.ofReal (hssq i).symm
          _ = _ := Complex.ofReal_pow (s i) 2
  let Di : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i => (s i : ℂ)⁻¹)
  let Ds : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i => (s i : ℂ))
  have hDiH : Diᴴ = Di := by
    ext i j
    by_cases hij : i = j <;>
      simp [Di, Matrix.conjTranspose_apply, hij, Ne.symm]
  have hDiDs : Di * Ds = 1 := by
    dsimp only [Di, Ds]
    rw [Matrix.diagonal_mul_diagonal]
    have he : (fun i => (s i : ℂ)⁻¹ * (s i : ℂ)) =
        (fun _ : Fin 2 => (1 : ℂ)) := by
      funext i
      exact inv_mul_cancel₀ (hsne i)
    rw [he]
    exact Matrix.diagonal_one
  have hDiSq : Di * Matrix.diagonal (fun i => (s i : ℂ) ^ 2) * Di = 1 := by
    dsimp only [Di]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have he : (fun i => (s i : ℂ)⁻¹ * (s i : ℂ) ^ 2 * (s i : ℂ)⁻¹) =
        (fun _ : Fin 2 => (1 : ℂ)) := by
      funext i
      field_simp [hsne i]
    rw [he]
    exact Matrix.diagonal_one
  let U : Matrix (Fin 2) (Fin 2) ℂ := Y * W * Di
  have hUU : Uᴴ * U = 1 := by
    calc
      _ = Di * ((Y * W)ᴴ * (Y * W)) * Di := by
        dsimp only [U]
        rw [Matrix.conjTranspose_mul, hDiH]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hgram_s]; exact hDiSq
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hUU
  have hWH : Wᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hWWh
  let V : Matrix (Fin 2) (Fin 2) ℂ := U * Wᴴ
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem hU hWH
  have hY : Y = U * Ds * Wᴴ := by
    symm
    calc
      _ = Y * W * (Di * Ds) * Wᴴ := by
        dsimp only [U]
        simp only [Matrix.mul_assoc]
      _ = Y := by
        rw [hDiDs, Matrix.mul_one, Matrix.mul_assoc, hWWh, Matrix.mul_one]
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i => ((s i - Real.sqrt a : ℝ) : ℂ))
  have hE : Ds - Real.sqrt a • (1 : Matrix (Fin 2) (Fin 2) ℂ) = E := by
    ext i j
    by_cases hij : i = j <;>
      simp [Ds, E, Matrix.smul_apply, Complex.real_smul, hij]
  have herr : Y - Real.sqrt a • V = U * E * Wᴴ := by
    rw [hY]
    dsimp only [V]
    rw [← hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  have hF : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt a • V) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius E := by
    rw [herr, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hWW),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ hUU]
  have hEsq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius E ^ 2 =
      (Real.sqrt a - Real.sqrt (a - ell 0)) ^ 2 +
      (Real.sqrt a - Real.sqrt (a - ell 1)) ^ 2 := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
    simp [E, Fin.sum_univ_two, s]
    simp only [← Complex.ofReal_sub, Complex.normSq_ofReal]
    ring
  obtain ⟨hden, hsq⟩ :=
    polar_two_deficit_square_bound ha (hell 0) (hell 1) hsum hqa
  refine ⟨V, hV, ?_⟩
  rw [hF]
  exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg E)
    (div_nonneg hq hden.le)).mp (hEsq.trans_le hsq)

end QuantumAlgorithm.OpenQuestions.MUB6
