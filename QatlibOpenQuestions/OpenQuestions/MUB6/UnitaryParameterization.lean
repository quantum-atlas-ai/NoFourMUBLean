module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryParameters
public import Qatlib.Concepts.NativeNumerics.PhaseSynthesis.FinitePhaseGrid
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

open scoped Matrix

private theorem cyclePhase_add (r s : ℝ) :
    cyclePhase (r + s) = cyclePhase r * cyclePhase s := by
  unfold cyclePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem cyclePhase_zero : cyclePhase 0 = 1 := by
  simp [cyclePhase]

private theorem cyclePhase_star (r : ℝ) :
    star (cyclePhase r) = cyclePhase (-r) := by
  unfold cyclePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem cyclePhase_neg_mul (r : ℝ) :
    cyclePhase (-r) * cyclePhase r = 1 := by
  rw [← cyclePhase_add, neg_add_cancel, cyclePhase_zero]

/-- The norm-scaled phase formula remains valid at zero, so no entry is divided by. -/
private theorem cyclePhase_norm_representation (z : ℂ) :
    ∃ beta : ℝ, 0 ≤ beta ∧ beta ≤ 1 ∧
      z = cyclePhase beta * (‖z‖ : ℂ) := by
  obtain ⟨theta, htheta0, hthetaMax, htheta⟩ :=
    Qatlib.Concepts.NativeNumerics.PhaseSynthesis.phase_angle_representative
      (Complex.exp ((Complex.arg z : ℂ) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I (Complex.arg z))
  have htwo : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let beta : ℝ := theta / (2 * Real.pi)
  have hangle : 2 * Real.pi * beta = theta := by
    dsimp [beta]
    field_simp [Real.pi_ne_zero]
  have hphase : cyclePhase beta = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    unfold cyclePhase
    rw [hangle]
    exact htheta
  refine ⟨beta, div_nonneg htheta0 htwo.le, ?_, ?_⟩
  · change theta / (2 * Real.pi) ≤ 1
    apply (div_le_iff₀ htwo).2
    linarith
  · rw [hphase, mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Every two-dimensional special unitary matrix has the standard form, including
zero entries. The adjugate argument uses only determinant one and a left inverse. -/
private theorem special_unitary_two_shape
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : S.det = 1) :
    S = !![S 0 0, S 0 1; -star (S 0 1), star (S 0 0)] ∧
      ‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 := by
  have hGram : Sᴴ * S = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hS.1
  have hAdj : S.adjugate * S = 1 := by
    simpa [hdet] using Matrix.adjugate_mul S
  have hShape : Sᴴ = S.adjugate := Matrix.left_inv_eq_left_inv hGram hAdj
  have h11 : S 1 1 = star (S 0 0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hShape
    simpa [Matrix.adjugate_fin_two] using h.symm
  have h10neg : star (S 0 1) = -S 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hShape
    simpa [Matrix.adjugate_fin_two] using h
  have h10 : S 1 0 = -star (S 0 1) := by
    rw [h10neg, neg_neg]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h10
    · exact h11
  · have hrow := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hS.2
    have hnormC : ((Complex.normSq (S 0 0) + Complex.normSq (S 0 1) : ℝ) : ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.star_def, Complex.mul_conj] using hrow
    have hnorm : Complex.normSq (S 0 0) + Complex.normSq (S 0 1) = 1 := by
      simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hnormC
    simpa only [Complex.normSq_eq_norm_sq] using hnorm

/-- The entire U(2) group has the closed four-cycle-parameter representation.
The construction includes both degenerate trigonometric endpoints. -/
theorem unitary_closed_parameterization
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ alpha t beta gamma : ℝ,
      0 ≤ alpha ∧ alpha ≤ 1 / 2 ∧ 0 ≤ t ∧ t ≤ 1 / 4 ∧
      0 ≤ beta ∧ beta ≤ 1 ∧ 0 ≤ gamma ∧ gamma ≤ 1 ∧
      V = unitaryCycles alpha t beta gamma := by
  have hdetNorm : ‖V.det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hV)
  obtain ⟨theta, htheta0, hthetaMax, htheta⟩ :=
    Qatlib.Concepts.NativeNumerics.PhaseSynthesis.phase_angle_representative V.det hdetNorm
  have htwo : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hfour : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
  let alpha : ℝ := theta / (4 * Real.pi)
  have halpha0 : 0 ≤ alpha := div_nonneg htheta0 hfour.le
  have halphaMax : alpha ≤ 1 / 2 := by
    change theta / (4 * Real.pi) ≤ 1 / 2
    apply (div_le_iff₀ hfour).2
    linarith
  have hangle : 2 * Real.pi * (alpha + alpha) = theta := by
    dsimp [alpha]
    field_simp [Real.pi_ne_zero]
    ring
  have hphaseSq : cyclePhase alpha * cyclePhase alpha = V.det := by
    rw [← cyclePhase_add]
    unfold cyclePhase
    rw [hangle]
    exact htheta
  let S : Matrix (Fin 2) (Fin 2) ℂ := cyclePhase (-alpha) • V
  have hSGram : Sᴴ * S = 1 := by
    dsimp only [S]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      cyclePhase_star, neg_neg]
    have hGram : Vᴴ * V = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using hV.1
    rw [hGram, mul_comm (cyclePhase alpha), cyclePhase_neg_mul, one_smul]
  have hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hSGram
  have hSdet : S.det = 1 := by
    dsimp only [S]
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin]
    rw [← hphaseSq]
    calc
      cyclePhase (-alpha) ^ 2 * (cyclePhase alpha * cyclePhase alpha) =
          (cyclePhase (-alpha) * cyclePhase alpha) ^ 2 := by ring
      _ = 1 := by rw [cyclePhase_neg_mul, one_pow]
  obtain ⟨hShape, hnorm⟩ := special_unitary_two_shape S hS hSdet
  let z : ℂ := S 0 0
  let w : ℂ := S 0 1
  have hzw : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := hnorm
  have hzMax : ‖z‖ ≤ 1 := by
    nlinarith [norm_nonneg z, sq_nonneg ‖w‖]
  let t : ℝ := Real.arccos ‖z‖ / (2 * Real.pi)
  have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg ‖z‖) htwo.le
  have htMax : t ≤ 1 / 4 := by
    change Real.arccos ‖z‖ / (2 * Real.pi) ≤ 1 / 4
    apply (div_le_iff₀ htwo).2
    have hb := Real.arccos_le_pi_div_two.mpr (norm_nonneg z)
    linarith
  have htAngle : 2 * Real.pi * t = Real.arccos ‖z‖ := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
  have hcos : Real.cos (2 * Real.pi * t) = ‖z‖ := by
    rw [htAngle]
    exact Real.cos_arccos (by linarith [norm_nonneg z]) hzMax
  have hsin : Real.sin (2 * Real.pi * t) = ‖w‖ := by
    rw [htAngle, Real.sin_arccos]
    have hs : 1 - ‖z‖ ^ 2 = ‖w‖ ^ 2 := by linarith [hzw]
    rw [hs, Real.sqrt_sq (norm_nonneg w)]
  obtain ⟨beta, hbeta0, hbetaMax, hzphase⟩ := cyclePhase_norm_representation z
  obtain ⟨gamma, hgamma0, hgammaMax, hwphase⟩ := cyclePhase_norm_representation w
  have hcore : S = !![
      cyclePhase beta * (Real.cos (2 * Real.pi * t) : ℂ),
      cyclePhase gamma * (Real.sin (2 * Real.pi * t) : ℂ);
      -cyclePhase (-gamma) * (Real.sin (2 * Real.pi * t) : ℂ),
      cyclePhase (-beta) * (Real.cos (2 * Real.pi * t) : ℂ)] := by
    change S = !![z, w; -star w, star z] at hShape
    rw [hShape, hzphase, hwphase]
    simp only [hcos, hsin]
    simp only [star_mul, cyclePhase_star, Complex.star_def, Complex.conj_ofReal,
      neg_mul, mul_comm]
  have hrecover : cyclePhase alpha • S = V := by
    dsimp only [S]
    rw [smul_smul, mul_comm (cyclePhase alpha), cyclePhase_neg_mul, one_smul]
  refine ⟨alpha, t, beta, gamma, halpha0, halphaMax, ht0, htMax,
    hbeta0, hbetaMax, hgamma0, hgammaMax, ?_⟩
  calc
    V = cyclePhase alpha • S := hrecover.symm
    _ = unitaryCycles alpha t beta gamma := by rw [hcore]; rfl

end QatlibDev.OpenQuestions.MUB6
