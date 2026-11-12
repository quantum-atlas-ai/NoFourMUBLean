import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseJacobian
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RationalKrawczyk
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6BallCover.ExclusionCheck
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis
open QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge

namespace Qatlib.MUB6Root
open MUB MUB6Phase
open scoped BigOperators

theorem phaseVector_norm (θ : Vec 5) (i : Fin 6) : ‖phaseVector θ i‖=1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [phaseVector]
  · exact phase_norm (θ j)

theorem wave_norm_bound (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1) (θ : Vec 5) (j : Fin 6) :
    ‖wave H θ j‖ ≤ 6 := by
  rw [wave,inner_apply]
  calc
    _ ≤ ∑ i : Fin 6, ‖(starRingEnd ℂ) (H i j) * phaseVector θ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 6, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by simpa [norm_mul,phaseVector_norm] using hH i j)
    _ = 6 := by simp

theorem wave_diff_bound (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (θ m r : Vec 5) (hr : ∀ i, |θ i-m i| ≤ r i) (j : Fin 6) :
    ‖wave H θ j-wave H m j‖ ≤ ∑ k, r k := by
  rw [wave_sum,wave_sum,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin 5, ‖(starRingEnd ℂ) (H k.succ j)*phase (θ k)-(starRingEnd ℂ) (H k.succ j)*phase (m k)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun k _ => by
      rw [← mul_sub,norm_mul,Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right (hH k.succ j) (norm_nonneg _)).trans
        (by simpa using (phase_distance (θ k) (m k)).trans (hr k)))

theorem waveColumn_norm_bound (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (θ : Vec 5) (j : Fin 6) (k : Fin 5) : ‖waveColumn H θ j k‖ ≤ 1 := by
  simpa [waveColumn,norm_mul,phase_norm] using hH k.succ j

theorem waveColumn_diff_bound (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (θ m r : Vec 5) (hr : ∀ i, |θ i-m i| ≤ r i) (j : Fin 6) (k : Fin 5) :
    ‖waveColumn H θ j k-waveColumn H m j k‖ ≤ r k := by
  rw [waveColumn,waveColumn,← mul_sub,norm_mul]
  simp only [norm_mul,Complex.norm_conj,Complex.norm_I,mul_one]
  exact (mul_le_mul_of_nonneg_right (hH k.succ j) (norm_nonneg _)).trans
    (by simpa using (phase_distance (θ k) (m k)).trans (hr k))

theorem real_product_diff (a b c d : ℂ) :
    |2*((starRingEnd ℂ) a*b).re-2*((starRingEnd ℂ) c*d).re| ≤
      2*(‖a-c‖*‖b‖+‖c‖*‖b-d‖) := by
  have he : (starRingEnd ℂ) a*b-(starRingEnd ℂ) c*d =
      (starRingEnd ℂ) (a-c)*b+(starRingEnd ℂ) c*(b-d) := by rw [map_sub]; ring
  calc
    _ = 2*|((starRingEnd ℂ) a*b-(starRingEnd ℂ) c*d).re| := by
      rw [Complex.sub_re,← mul_sub,abs_mul]; norm_num
    _ ≤ 2*‖(starRingEnd ℂ) a*b-(starRingEnd ℂ) c*d‖ := by
      gcongr; exact Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [he]
      have ht := norm_add_le ((starRingEnd ℂ) (a-c)*b) ((starRingEnd ℂ) c*(b-d))
      simp only [norm_mul,Complex.norm_conj] at ht
      linarith

theorem jacobian_re (H : MatrixSix) (θ : Vec 5) (j k : Fin 5) :
    jacobian H θ j k = 2*((starRingEnd ℂ) (wave H θ j.castSucc)*waveColumn H θ j.castSucc k).re := by
  simp [jacobian,Complex.mul_re]

theorem jacobian_variation (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (θ m r : Vec 5) (hr : ∀ i, |θ i-m i| ≤ r i) (j k : Fin 5) :
    |jacobian H θ j k-jacobian H m j k| ≤ 2*(∑ i, r i)+12*r k := by
  rw [jacobian_re,jacobian_re]
  have h := real_product_diff (wave H θ j.castSucc) (waveColumn H θ j.castSucc k)
    (wave H m j.castSucc) (waveColumn H m j.castSucc k)
  have h1 := mul_le_mul (wave_diff_bound H hH θ m r hr j.castSucc)
    (waveColumn_norm_bound H hH θ j.castSucc k) (norm_nonneg _)
    (Finset.sum_nonneg (fun i _ => (abs_nonneg (θ i-m i)).trans (hr i)))
  have h2 := mul_le_mul (wave_norm_bound H hH m j.castSucc)
    (waveColumn_diff_bound H hH θ m r hr j.castSucc k) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
  nlinarith

/-- Whole-box derivative Bounds reduce to a finite point approximation plus an explicit budget. -/
theorem bounds_of_center (H : MatrixSix) (hH : ∀ i j, ‖H i j‖ ≤ 1)
    (b : QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.Box (Fin 5)) (w : Witness 5) (dc : QMat 5)
    (hf : ∀ i, |residual H (fun j => (midpoint b j : ℝ)) i-(w.f i : ℝ)| ≤ (w.fr i : ℝ))
    (hJ : ∀ i j, |jacobian H (fun k => (midpoint b k : ℝ)) i j-(w.C i j : ℝ)| ≤ (dc i j : ℝ))
    (hbudget : ∀ i j, dc i j+2*(∑ k, radius b k)+12*radius b j ≤ w.D i j) :
    Bounds (residual H) (jacobian H) b w := by
  refine ⟨hf,?_⟩
  intro θ hθ i j
  have hr (k : Fin 5) : |θ k-(midpoint b k : ℝ)| ≤ (radius b k : ℝ) :=
    QatlibDev.OpenQuestions.OrderedSearch.TiSdpBridge.midpoint_bound _ _ _ (hθ k).1 (hθ k).2
  have hv := jacobian_variation H hH θ (fun k => (midpoint b k : ℝ))
    (fun k => (radius b k : ℝ)) hr i j
  have ht := abs_sub_le (jacobian H θ i j)
    (jacobian H (fun k => (midpoint b k : ℝ)) i j) (w.C i j : ℝ)
  have hb : (dc i j : ℝ)+2*(∑ k, (radius b k : ℝ))+12*(radius b j : ℝ) ≤ (w.D i j : ℝ) := by
    exact_mod_cast hbudget i j
  linarith [hJ i j]
end Qatlib.MUB6Root
