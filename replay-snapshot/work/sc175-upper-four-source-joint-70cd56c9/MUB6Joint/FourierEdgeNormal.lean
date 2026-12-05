import MUB6Joint.FourierSixAngle
import NoFourMUBs.NormalBound
import NoFourMUBs.SeedAtlas.XShape
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeGram
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalDirections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

/-! The physical normalization of the Fourier edge ball's normal derivative. -/
namespace MUB6Joint.FourierEdgeNormal
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierNormalSpectrum QatlibOpenQuestions.MUB6.FourierEdgeGram

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private theorem x_index (i : I6) : xidx i = (ix i).val := by
  rcases i with i | i
  · rfl
  · rfl

private theorem sin_root (k : Fin 6) :
    Real.sin (Real.pi * (k.val : ℝ) / 3) = Real.sqrt 3 * (waves 2 k : ℝ) / 2 := by
  fin_cases k
  · norm_num [waves]
  · norm_num [waves, Real.sin_pi_div_three]
  · change Real.sin (Real.pi * (2 : ℝ) / 3) = _
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    norm_num [waves, Real.sin_pi_div_three]
  · change Real.sin (Real.pi * (3 : ℝ) / 3) = _
    rw [show Real.pi * 3 / 3 = Real.pi by ring, Real.sin_pi]
    norm_num [waves]
  · change Real.sin (Real.pi * (4 : ℝ) / 3) = _
    rw [show Real.pi * 4 / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.sin_two_pi_sub, Real.sin_pi_sub]
    norm_num [waves, Real.sin_pi_div_three]
  · change Real.sin (Real.pi * (5 : ℝ) / 3) = _
    rw [show Real.pi * 5 / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub]
    norm_num [waves, Real.sin_pi_div_three]

private theorem phase_entry (a c : Fin 6) :
    let root := residue a c
    (phaseMat F6phase (ix.symm a) (ix.symm c)).re = (waves 1 root : ℝ) / 2 ∧
    (phaseMat F6phase (ix.symm a) (ix.symm c)).im = Real.sqrt 3 * (waves 2 root : ℝ) / 2 := by
  dsimp only
  unfold phaseMat F6phase
  simp only [Matrix.of_apply, x_index, Equiv.apply_symm_apply,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨FourierSixAngle.cos_root (residue a c), sin_root (residue a c)⟩

private noncomputable def coords (ν : RMat6) (p : Index) : ℝ := ν (ix.symm p.1) (ix.symm p.2)

private theorem read_row (c : Fin 6 → ℤ) (v : Index → ℝ) (a b : Fin 6) :
    (∑ p : Index, ((row_sign a b p.1 * c p.2 : ℤ) : ℝ) * v p) =
      ∑ j, (c j : ℝ) * (v (a,j) - v (b,j)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row_sign, Int.cast_mul, Int.cast_sub, apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have at_row (k : Fin 6) : (∑ i : Fin 6, if k = i then (c j : ℝ) * v (i,j) else 0) =
      (c j : ℝ) * v (k,j) := by simp
  rw [at_row, at_row, mul_sub]

private theorem relative_phase (a b j : Fin 6) :
    let z := phaseMat F6phase (ix.symm a) (ix.symm j) *
      star (phaseMat F6phase (ix.symm b) (ix.symm j))
    z.re = (rc a b j : ℝ) / 4 ∧ z.im = Real.sqrt 3 * (ic a b j : ℝ) / 4 := by
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨ar,ai⟩ := phase_entry a j
  obtain ⟨br,bi⟩ := phase_entry b j
  dsimp only
  constructor
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, ar, ai, br, bi]
    calc
      _ = ((waves 1 (residue a j) : ℝ) * (waves 1 (residue b j) : ℝ) +
          (Real.sqrt 3)^2 * (waves 2 (residue a j) : ℝ) * (waves 2 (residue b j) : ℝ)) / 4 := by ring
      _ = _ := by simp [sq, rc]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, ar, ai, br, bi,
      ic, Int.cast_sub, Int.cast_mul]
    ring

private theorem derivative_components (ν : RMat6) (a b : Fin 6) :
    let J := Jac F6phase ν (ix.symm a) (ix.symm b)
    J.re = -(Real.sqrt 3) * (∑ p : Index, (imagCoeff a b p : ℝ) * coords ν p) / 4 ∧
    J.im = (∑ p : Index, (realCoeff a b p : ℝ) * coords ν p) / 4 := by
  dsimp only
  unfold Jac
  simp only [Matrix.of_apply, Complex.re_sum, Complex.im_sum, imagCoeff, realCoeff, read_row,
    Finset.mul_sum, Finset.sum_div]
  constructor
  · rw [← ix.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hr,hi⟩ := relative_phase a b j
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, hr, hi, coords]
    ring
  · rw [← ix.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hr,hi⟩ := relative_phase a b j
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, hr, hi, coords]
    ring

private theorem expand_square (s : Index → ℤ) (v : Index → ℝ) :
    (∑ p, (s p : ℝ) * v p) ^ 2 = ∑ p, ∑ q, v p * ((s p : ℝ) * (s q : ℝ)) * v q := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem pair_norm (ν : RMat6) (a b : Fin 6) :
    16 * ‖Jac F6phase ν (ix.symm a) (ix.symm b)‖ ^ 2 =
      ∑ p : Index, ∑ q : Index, coords ν p * (pairCoeff a b p q : ℝ) * coords ν q := by
  obtain ⟨hre,him⟩ := derivative_components ν a b
  have scale : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have scaled : 16 * (-(Real.sqrt 3) *
      (∑ p : Index, (imagCoeff a b p : ℝ) * coords ν p) / 4 *
      (-(Real.sqrt 3) * (∑ p : Index, (imagCoeff a b p : ℝ) * coords ν p) / 4) +
      (∑ p : Index, (realCoeff a b p : ℝ) * coords ν p) / 4 *
      ((∑ p : Index, (realCoeff a b p : ℝ) * coords ν p) / 4)) =
    (∑ p : Index, (realCoeff a b p : ℝ) * coords ν p)^2 +
      3 * (∑ p : Index, (imagCoeff a b p : ℝ) * coords ν p)^2 := by
    calc
      _ = (∑ p : Index, (realCoeff a b p : ℝ) * coords ν p)^2 +
          Real.sqrt 3 ^ 2 * (∑ p : Index, (imagCoeff a b p : ℝ) * coords ν p)^2 := by ring
      _ = _ := by rw [scale]
  rw [scaled, expand_square, expand_square]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [pairCoeff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem collect_pairs (ν : RMat6) :
    (∑ a : Fin 6, ∑ b : Fin 6, ∑ p : Index, ∑ q : Index,
      coords ν p * (pairCoeff a b p q : ℝ) * coords ν q) =
      16 * ∑ p : Index, ∑ q : Index, coords ν p * (gram p q : ℝ) * coords ν q := by
  calc
    _ = ∑ p : Index, ∑ a : Fin 6, ∑ b : Fin 6, ∑ q : Index,
        coords ν p * (pairCoeff a b p q : ℝ) * coords ν q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ p : Index, ∑ q : Index, ∑ a : Fin 6, ∑ b : Fin 6,
        coords ν p * (pairCoeff a b p q : ℝ) * coords ν q := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ← Int.cast_sum, coefficient, Int.cast_mul,
        Int.cast_ofNat]
      ring

/-- The integer Gram form is twice the squared physical output norm at the original Fourier phase. -/
theorem output_gram (ν : RMat6) : 2 * outNorm (Jac F6phase ν)^2 =
    ∑ p : Index, ∑ q : Index, coords ν p * (gram p q : ℝ) * coords ν q := by
  rw [outNorm_sq]
  have h : (∑ a : I6, ∑ b : I6, ‖Jac F6phase ν a b‖ ^ 2) =
      ∑ a : Fin 6, ∑ b : Fin 6, ‖Jac F6phase ν (ix.symm a) (ix.symm b)‖ ^ 2 := by
    rw [ix.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ix.symm.sum_comp]
  rw [h]
  have e := collect_pairs ν
  simp only [← pair_norm, ← Finset.mul_sum] at e
  linarith only [e]

/-- A real Fourier tangent frame whose four directions span the horizontal zero modes. -/
noncomputable def frame (k : Fin 4) : RMat6 :=
  Matrix.of fun a b => (mode (tangent k) (ix a,ix b) : ℝ)

/-- The exact physical normal bound required by the Fourier edge geometry, for the explicit Fourier mode frame. -/
theorem normal_gap (ν : RMat6) (hν : IsHorizontal ν)
    (perp : ∀ k, ∑ a, ∑ b, frame k a b * ν a b = 0) :
    Real.sqrt 3 * frob ν ≤ outNorm (Jac F6phase ν) := by
  have hvrow (a : Fin 6) : ∑ b, coords ν (a,b) = 0 := by
    unfold coords
    rw [ix.symm.sum_comp]
    exact hν.1 _
  have hvcol (b : Fin 6) : ∑ a, coords ν (a,b) = 0 := by
    unfold coords
    rw [ix.symm.sum_comp]
    exact hν.2 _
  have hvperp (k : Fin 4) : ∑ p : Index, (mode (tangent k) p : ℝ) * coords ν p = 0 := by
    rw [Fintype.sum_prod_type]
    have e (a : Fin 6) : ∑ b : Fin 6, (mode (tangent k) (a,b) : ℝ) * coords ν (a,b) =
        ∑ b : I6, frame k (ix.symm a) b * ν (ix.symm a) b := by
      rw [← ix.symm.sum_comp]
      simp only [frame, Matrix.of_apply, coords, Equiv.apply_symm_apply]
    simp only [e, ix.symm.sum_comp]
    exact perp k
  have bound := horizontal_gap (coords ν) hvrow hvcol hvperp
  rw [← output_gram] at bound
  have norm_inputs : frob ν ^ 2 = ∑ p : Index, (coords ν p)^2 := by
    rw [frob_eq_sqrt, Real.sq_sqrt (sumsq_nonneg _), Fintype.sum_prod_type]
    unfold coords sumsq
    simp only [ix.symm.sum_comp]
  have nonneg : 0 ≤ frob ν := by rw [frob_eq_sqrt]; exact Real.sqrt_nonneg _
  apply (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) nonneg)
    (outNorm_nonneg _) two_ne_zero).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), norm_inputs]
  linarith only [bound]

#print axioms output_gram
#print axioms normal_gap
run_cmd do
  for decl in #[``output_gram, ``normal_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.FourierEdgeNormal
