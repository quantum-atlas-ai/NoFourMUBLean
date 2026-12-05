module

public import Qatlib.Concepts.WalkSearch.Spectral.Approximation
public import Qatlib.Concepts.CoherentSim.CoherentOAA.BlockRobustness
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Tower

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-!
OQ source-PR candidate. Explicit inverse identities supply the spectral
gap; a norm bound on a total-definition matrix inverse is not a substitute.
The inverse matrix is proof evidence and never enters a gate producer.
-/
set_option autoImplicit false
namespace Qatlib.HermitianInverseApproximationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem eigen_action (D : Matrix I I ℂ) (hD : D.IsHermitian) (i : I) :
    D.toEuclideanLin (hD.eigenvectorBasis i)=(hD.eigenvalues i : ℂ) • hD.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have h := congrFun (hD.mulVec_eigenvectorBasis i) j
  simpa only [Matrix.toLpLin_apply,PiLp.smul_apply,Pi.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] using! h

theorem inverse_eigen_action (D E : Matrix I I ℂ) (hD : D.IsHermitian)
    (hED : E*D=1) (κ : ℝ) (hκ : 0 < κ) (hDnorm : ‖D‖ ≤ 1) (hEnorm : ‖E‖ ≤ κ) (i : I) :
    |hD.eigenvalues i| ∈ Set.Icc κ⁻¹ 1 ∧
      E.toEuclideanLin (hD.eigenvectorBasis i)=((hD.eigenvalues i : ℂ)⁻¹) • hD.eigenvectorBasis i := by
  let v := hD.eigenvectorBasis i
  let lam := hD.eigenvalues i
  have hv : ‖v‖=1 := hD.eigenvectorBasis.orthonormal.1 i
  have hd : D.toEuclideanLin v=(lam : ℂ) • v := eigen_action D hD i
  have hcomp : E.toEuclideanLin (D.toEuclideanLin v)=v := by
    rw [← LinearMap.comp_apply,← Matrix.toLpLin_mul_same,hED]
    simp
  have hup : ‖D.toEuclideanLin v‖ ≤ ‖D‖*‖v‖ := Matrix.l2_opNorm_mulVec D v
  have hDn : ‖D.toEuclideanLin v‖=|lam| := by rw [hd,norm_smul,hv,mul_one]; simp
  have hupper : |lam| ≤ 1 := by rw [hDn,hv,mul_one] at hup; exact hup.trans hDnorm
  have he : ‖E.toEuclideanLin (D.toEuclideanLin v)‖ ≤ ‖E‖*‖D.toEuclideanLin v‖ :=
    Matrix.l2_opNorm_mulVec E (D.toEuclideanLin v)
  rw [hcomp,hv,hDn] at he
  have hlow : 1 ≤ κ*|lam| := he.trans (mul_le_mul_of_nonneg_right hEnorm (abs_nonneg lam))
  have hgap : κ⁻¹ ≤ |lam| := (inv_le_iff_one_le_mul₀ hκ).mpr (by simpa only [mul_comm] using hlow)
  have hnz : (lam : ℂ) ≠ 0 := by
    have hp : 0 < |lam| := (inv_pos.mpr hκ).trans_le hgap
    exact_mod_cast (abs_pos.mp hp)
  have hEV : (lam : ℂ) • E.toEuclideanLin v=v := by
    rw [hd,LinearMap.map_smul] at hcomp
    exact hcomp
  refine ⟨⟨hgap,hupper⟩,?_⟩
  calc
    _ = (lam : ℂ)⁻¹ • ((lam : ℂ) • E.toEuclideanLin v) := by rw [smul_smul,inv_mul_cancel₀ hnz,one_smul]
    _ = _ := by rw [hEV]

theorem polynomial_inverse_error (D E : Matrix I I ℂ) (hD : D.IsHermitian)
    (hED : E*D=1) (κ : ℝ) (hκ : 0 < κ) (hDnorm : ‖D‖ ≤ 1) (hEnorm : ‖E‖ ≤ κ)
    (p : Polynomial ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hscalar : ∀ x : ℝ, |x| ∈ Set.Icc κ⁻¹ 1 → |p.eval x-x⁻¹| ≤ ε) :
    ‖aeval D p-E‖ ≤ ε := by
  have hd := aeval_eq_spectralDiagonal_of_action hD.eigenvectorBasis D
    (fun i => (hD.eigenvalues i : ℂ)) (eigen_action D hD) (p.map Complex.ofRealHom)
  have he := eq_spectralDiagonal_of_action hD.eigenvectorBasis E
    (fun i => (hD.eigenvalues i : ℂ)⁻¹)
    (fun i => (inverse_eigen_action D E hD hED κ hκ hDnorm hEnorm i).2)
  have hp : aeval D (p.map Complex.ofRealHom)=aeval D p := aeval_map_algebraMap ℂ D p
  rw [hp] at hd
  rw [hd,he]
  apply spectralDiagonal_error_le _ _ _ hε
  intro i
  have hs := hscalar (hD.eigenvalues i) (inverse_eigen_action D E hD hED κ hκ hDnorm hEnorm i).1
  have hv : (p.map Complex.ofRealHom).eval (hD.eigenvalues i : ℂ)=((p.eval (hD.eigenvalues i) : ℝ) : ℂ) := by
    exact Polynomial.eval_map_apply (p := p) Complex.ofRealHom (hD.eigenvalues i)
  rw [hv,← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hs

#print axioms inverse_eigen_action
#print axioms polynomial_inverse_error
end Qatlib.HermitianInverseApproximationCandidate
