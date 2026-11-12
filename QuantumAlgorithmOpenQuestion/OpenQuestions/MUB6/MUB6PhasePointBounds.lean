import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseVariation
set_option backward.isDefEq.respectTransparency false
open QatlibDev.OpenQuestions.Mub6BallCover.ExclusionCheck
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

namespace Qatlib.MUB6Root
open MUB MUB6Phase
open scoped BigOperators

noncomputable def polynomialWave (A : MatrixSix) (m : Vec 5) (j : Fin 6) : ℂ :=
  (starRingEnd ℂ) (A 0 j) + ∑ k : Fin 5, (starRingEnd ℂ) (A k.succ j)*polynomial32 (m k)
noncomputable def polynomialColumn (A : MatrixSix) (m : Vec 5) (j : Fin 6) (k : Fin 5) : ℂ :=
  (starRingEnd ℂ) (A k.succ j)*Complex.I*polynomial32 (m k)

noncomputable def scalarPhaseError (eta : ℝ) : ℝ := eta+(1+eta)/100000000
noncomputable def scalarWaveError (eta : ℝ) : ℝ := 6*eta+5*(1+eta)/100000000

theorem approximate_phase_product (h a : ℂ) (eta x : ℝ)
    (he : 0 ≤ eta) (hh : ‖h‖ ≤ 1) (ha : ‖h-a‖ ≤ eta) (hx : |x| ≤ 7) :
    ‖h*phase x-a*polynomial32 x‖ ≤ scalarPhaseError eta := by
  have han : ‖a‖ ≤ 1+eta := by
    have hs := norm_sub_norm_le a h
    rw [norm_sub_rev] at hs
    linarith
  have hid : h*phase x-a*polynomial32 x = (h-a)*phase x+a*(phase x-polynomial32 x) := by ring
  rw [hid]
  have hb := norm_add_le ((h-a)*phase x) (a*(phase x-polynomial32 x))
  simp only [norm_mul,phase_norm,mul_one] at hb
  have hm := mul_le_mul han (phase_polynomial_error x hx) (norm_nonneg _)
    (by linarith : 0 ≤ 1+eta)
  dsimp [scalarPhaseError]
  nlinarith

theorem polynomialWave_error (H A : MatrixSix) (eta : ℝ) (he : 0 ≤ eta)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-A i j‖ ≤ eta)
    (m : Vec 5) (hm : ∀ k, |m k| ≤ 7) (j : Fin 6) :
    ‖wave H m j-polynomialWave A m j‖ ≤ scalarWaveError eta := by
  rw [wave_sum,polynomialWave]
  have hid : (starRingEnd ℂ) (H 0 j)+(∑ k : Fin 5, (starRingEnd ℂ) (H k.succ j)*phase (m k))-
      ((starRingEnd ℂ) (A 0 j)+∑ k : Fin 5, (starRingEnd ℂ) (A k.succ j)*polynomial32 (m k)) =
      ((starRingEnd ℂ) (H 0 j)-(starRingEnd ℂ) (A 0 j))+
      ∑ k : Fin 5, ((starRingEnd ℂ) (H k.succ j)*phase (m k)-(starRingEnd ℂ) (A k.succ j)*polynomial32 (m k)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hid]
  have hn0 : ‖(starRingEnd ℂ) (H 0 j)-(starRingEnd ℂ) (A 0 j)‖ ≤ eta := by
    simpa only [← map_sub,Complex.norm_conj] using hA 0 j
  have hn (k : Fin 5) := approximate_phase_product ((starRingEnd ℂ) (H k.succ j))
    ((starRingEnd ℂ) (A k.succ j)) eta (m k) he
    (by simpa using hH k.succ j) (by simpa only [← map_sub,Complex.norm_conj] using hA k.succ j) (hm k)
  calc
    _ ≤ ‖(starRingEnd ℂ) (H 0 j)-(starRingEnd ℂ) (A 0 j)‖+
      ‖∑ k : Fin 5, ((starRingEnd ℂ) (H k.succ j)*phase (m k)-(starRingEnd ℂ) (A k.succ j)*polynomial32 (m k))‖ := norm_add_le _ _
    _ ≤ eta+∑ _k : Fin 5, scalarPhaseError eta := add_le_add hn0
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hn k)))
    _ = _ := by simp [scalarWaveError,scalarPhaseError]; ring

theorem polynomialColumn_error (H A : MatrixSix) (eta : ℝ) (he : 0 ≤ eta)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-A i j‖ ≤ eta)
    (m : Vec 5) (hm : ∀ k, |m k| ≤ 7) (j : Fin 6) (k : Fin 5) :
    ‖waveColumn H m j k-polynomialColumn A m j k‖ ≤ scalarPhaseError eta := by
  apply approximate_phase_product _ _ eta (m k) he
  · simpa [norm_mul] using hH k.succ j
  · simpa only [← sub_mul,← map_sub,norm_mul,Complex.norm_I,mul_one,Complex.norm_conj] using hA k.succ j
  · exact hm k

private theorem normSq_diff (z w : ℂ) :
    |Complex.normSq z-Complex.normSq w| ≤ ‖z-w‖*(‖z‖+‖w‖) := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hid : ‖z‖^2-‖w‖^2=(‖z‖-‖w‖)*(‖z‖+‖w‖) := by ring
  rw [hid,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z w) (add_nonneg (norm_nonneg _) (norm_nonneg _))

noncomputable def polynomialResidual (A : MatrixSix) (m : Vec 5) : Vec 5 :=
  fun j => Complex.normSq (polynomialWave A m j.castSucc)-6
noncomputable def polynomialJacobian (A : MatrixSix) (m : Vec 5) : Mat 5 :=
  fun j k => 2*((starRingEnd ℂ) (polynomialWave A m j.castSucc)*polynomialColumn A m j.castSucc k).re

noncomputable def residualError (eta : ℝ) : ℝ := scalarWaveError eta*(12+scalarWaveError eta)
noncomputable def jacobianPointError (eta : ℝ) : ℝ :=
  2*(scalarWaveError eta+(6+scalarWaveError eta)*scalarPhaseError eta)

theorem residual_point_error (H A : MatrixSix) (eta : ℝ) (he : 0 ≤ eta)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-A i j‖ ≤ eta)
    (m : Vec 5) (hm : ∀ k, |m k| ≤ 7) (j : Fin 5) :
    |residual H m j-polynomialResidual A m j| ≤ residualError eta := by
  have hw := polynomialWave_error H A eta he hH hA m hm j.castSucc
  have hn := wave_norm_bound H hH m j.castSucc
  have hp : ‖polynomialWave A m j.castSucc‖ ≤ 6+scalarWaveError eta := by
    have h := norm_sub_norm_le (polynomialWave A m j.castSucc) (wave H m j.castSucc)
    rw [norm_sub_rev] at h
    linarith
  have ew := (norm_nonneg _).trans hw
  simp only [residual,polynomialResidual,sub_sub_sub_cancel_right]
  exact (normSq_diff _ _).trans (mul_le_mul hw (by linarith :
    ‖wave H m j.castSucc‖+‖polynomialWave A m j.castSucc‖ ≤ 12+scalarWaveError eta)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ew)

theorem jacobian_point_error (H A : MatrixSix) (eta : ℝ) (he : 0 ≤ eta)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-A i j‖ ≤ eta)
    (m : Vec 5) (hm : ∀ k, |m k| ≤ 7) (j k : Fin 5) :
    |jacobian H m j k-polynomialJacobian A m j k| ≤ jacobianPointError eta := by
  have hw := polynomialWave_error H A eta he hH hA m hm j.castSucc
  have hd := polynomialColumn_error H A eta he hH hA m hm j.castSucc k
  have hn := wave_norm_bound H hH m j.castSucc
  have hp : ‖polynomialWave A m j.castSucc‖ ≤ 6+scalarWaveError eta := by
    have h := norm_sub_norm_le (polynomialWave A m j.castSucc) (wave H m j.castSucc)
    rw [norm_sub_rev] at h
    linarith
  have ew := (norm_nonneg _).trans hw
  have h1 := mul_le_mul hw (waveColumn_norm_bound H hH m j.castSucc k) (norm_nonneg _) ew
  have h2 := mul_le_mul hp hd (norm_nonneg _) (by linarith : 0 ≤ 6+scalarWaveError eta)
  rw [jacobian_re]
  have h := real_product_diff (wave H m j.castSucc) (waveColumn H m j.castSucc k)
    (polynomialWave A m j.castSucc) (polynomialColumn A m j.castSucc k)
  dsimp [polynomialJacobian,jacobianPointError]
  nlinarith

end Qatlib.MUB6Root
