import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RootMeanValue
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhysicalPhaseCover
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.MUB6Phase.Exact
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6BallCover.ExclusionCheck
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

namespace Qatlib.MUB6Root
open MUB6Phase MUB6Phase.Exact
open scoped BigOperators

noncomputable def wave (H : MatrixSix) (θ : Vec 5) (j : Fin 6) : ℂ :=
  Qatlib.Foundations.PureStateMath.Inner (fun i => H i j) (phaseVector θ)
noncomputable def waveColumn (H : MatrixSix) (θ : Vec 5) (j : Fin 6) (k : Fin 5) : ℂ :=
  (starRingEnd ℂ) (H k.succ j) * Complex.I * phase (θ k)
noncomputable def residual (H : MatrixSix) (θ : Vec 5) : Vec 5 :=
  fun j => Complex.normSq (wave H θ j.castSucc)-6
noncomputable def jacobian (H : MatrixSix) (θ : Vec 5) : Mat 5 := fun j k =>
  2 * ((wave H θ j.castSucc).re * (waveColumn H θ j.castSucc k).re +
    (wave H θ j.castSucc).im * (waveColumn H θ j.castSucc k).im)

theorem phase_affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s => phase (a+s*b))
      (Complex.I * (b : ℂ) * phase (a+t*b)) t := by
  have h := ((((hasDerivAt_id t).mul_const b).const_add a).ofReal_comp.const_mul Complex.I).cexp
  simpa only [phase, id_eq, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using h

theorem wave_sum (H : MatrixSix) (θ : Vec 5) (j : Fin 6) :
    wave H θ j = (starRingEnd ℂ) (H 0 j) +
      ∑ k : Fin 5, (starRingEnd ℂ) (H k.succ j) * phase (θ k) := by
  rw [wave,inner_apply,Fin.sum_univ_succ]
  simp [phaseVector]

theorem wave_along_deriv (H : MatrixSix) (m x : Vec 5) (t : ℝ) (j : Fin 6) :
    HasDerivAt (fun s => wave H (line m x s) j)
      (∑ k, waveColumn H (line m x t) j k * ((x k-m k : ℝ) : ℂ)) t := by
  have hd (k : Fin 5) : HasDerivAt
      (fun s => (starRingEnd ℂ) (H k.succ j) * phase (m k+s*(x k-m k)))
      (waveColumn H (line m x t) j k * ((x k-m k : ℝ) : ℂ)) t := by
    convert (phase_affine_deriv (m k) (x k-m k) t).const_mul ((starRingEnd ℂ) (H k.succ j)) using 1
    dsimp [waveColumn,line]
    ring
  have h := (HasDerivAt.sum (fun k (_ : k ∈ Finset.univ) => hd k)).const_add ((starRingEnd ℂ) (H 0 j))
  simpa only [wave_sum, line, Finset.sum_apply] using h

theorem residual_along_derivative (H : MatrixSix) : AlongDerivative (residual H) (jacobian H) := by
  intro m x t j
  have hw := wave_along_deriv H m x t j.castSucc
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have h := ((hr.pow 2).add (hi.pow 2)).sub_const 6
  convert h using 1
  · funext s
    simp [residual,Complex.normSq_apply,pow_two]
  · simp [jacobian,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem phaseSolution_zero (H : MatrixSix) (θ : Vec 5) (h : PhaseSolution H θ) :
    residual H θ=0 := by funext j; exact sub_eq_zero.mpr (h j.castSucc)
end Qatlib.MUB6Root
