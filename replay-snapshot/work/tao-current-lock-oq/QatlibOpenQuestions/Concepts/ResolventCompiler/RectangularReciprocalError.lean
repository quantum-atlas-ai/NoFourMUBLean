module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalIntegerError
public import Qatlib.Concepts.CoherentSim.CoherentOAA.Pseudoinverse
public import Qatlib.Concepts.SignalPrimitive.HermitianQSVT
public import Mathlib.RingTheory.Polynomial.Tower

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ source-PR candidate. The explicit odd reciprocal polynomial
approximates the rectangular Moore--Penrose inverse through the lower
dilation corner. Only positive singular values need a gap; arbitrary
kernel dimensions and empty types are retained. -/
set_option autoImplicit false
namespace Qatlib.RectangularReciprocalErrorCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial
open ReciprocalChebyshevDataCandidate ReciprocalIntegerErrorCandidate

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

theorem real_polynomial_adjoint (A : Matrix I I ℂ) (hA : Aᴴ=A) (p : Polynomial ℝ) :
    (aeval A p)ᴴ=aeval A p := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    simp only [map_add,Matrix.conjTranspose_add,hp,hq]
  · intro n a
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_pow,hA,star_trivial]

theorem odd_dilation12 (A : Matrix O I ℂ) (p : Polynomial ℝ) (d : ℕ)
    (hp : HasRealParity d p) (hd : d%2=1) :
    (aeval (hermitianDilation A) p).toBlocks₁₂=
      oddSingularTransform A (fun x => ((p.eval x : ℝ) : ℂ)) := by
  obtain ⟨q,hq⟩ := hermitian_odd_polynomial_factor hp hd
  have hm : p.map Complex.ofRealHom=oddSingularPolynomial (q.map Complex.ofRealHom) := by
    rw [hq]
    simp only [Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,Polynomial.map_pow,
      oddSingularPolynomial,evenSingularPolynomial]
  have hv : aeval (hermitianDilation A) (p.map Complex.ofRealHom)=
      aeval (hermitianDilation A) p := aeval_map_algebraMap ℂ (hermitianDilation A) p
  rw [← hv,hm,aeval_oddSingularPolynomial]
  simp only [Matrix.toBlocks_fromBlocks₁₂]
  rw [mul_gram_aeval_eq_oddSingularTransform]
  congr 1
  funext x
  have hqe : (q.map Complex.ofRealHom).eval ((x^2 : ℝ) : ℂ)=((q.eval (x^2) : ℝ) : ℂ) :=
    Polynomial.eval_map_apply (p := q) Complex.ofRealHom (x^2)
  rw [← Complex.ofReal_pow,hqe,hq]
  simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,Polynomial.eval_pow,
    Complex.ofReal_mul]

theorem odd_dilation21 (A : Matrix O I ℂ) (p : Polynomial ℝ) (d : ℕ)
    (hp : HasRealParity d p) (hd : d%2=1) :
    (aeval (hermitianDilation A) p).toBlocks₂₁=
      (oddSingularTransform A (fun x => ((p.eval x : ℝ) : ℂ)))ᴴ := by
  have hself := real_polynomial_adjoint (hermitianDilation A) (hermitianDilation_adjoint A) p
  have h := congrArg (fun M : Matrix (O ⊕ I) (O ⊕ I) ℂ => M.toBlocks₁₂) hself
  have he : ((aeval (hermitianDilation A) p).toBlocks₂₁)ᴴ=
      (aeval (hermitianDilation A) p).toBlocks₁₂ := h
  rw [odd_dilation12 A p d hp hd] at he
  simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose he

theorem compress_dilation21 (M : Matrix (O ⊕ I) (O ⊕ I) ℂ) :
    compress dilationRightᴴ M dilationLeftᴴ=M.toBlocks₂₁ := by
  unfold compress
  rw [Matrix.conjTranspose_conjTranspose]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [dilationLeft,dilationRight,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]

theorem pseudoinverse_block_error (A : Matrix O I ℂ) (κ p : ℕ) (hκ : 2 ≤ κ)
    (hgap : ∀ i : Fin (Fintype.card I), 0 < matrixSingularValues A i →
      matrixSingularValues A i ∈ Set.Icc (κ : ℝ)⁻¹ 1) :
    ‖compress dilationRightᴴ
      (aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p)))
      dilationLeftᴴ-matrixPseudoinverse A‖ ≤ ((2 : ℝ)^p)⁻¹ := by
  have hpar : HasRealParity (2*cutoffJ κ p+1) (polynomial (cutoffB κ p) (cutoffJ κ p)) := by
    rw [polynomial_eq_truncation]
    exact (nearOptimalReciprocalTruncation_degree_parity _ _).2.1
  rw [compress_dilation21,odd_dilation21 A _ _ hpar (by omega),matrixPseudoinverse,
    ← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  apply oddSingularTransform_error_le_positive A _ _ (by positivity)
  intro i hi
  rw [← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (integer_cutoff_error κ p hκ _ (by simpa only [abs_of_pos hi] using hgap i hi)).le

#print axioms odd_dilation21
#print axioms pseudoinverse_block_error
end Qatlib.RectangularReciprocalErrorCandidate
