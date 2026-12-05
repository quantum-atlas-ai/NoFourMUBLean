import QatlibOpenQuestions.Concepts.ResolventCompiler.FourierResolventCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.IntegerResolventMoments
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Every block of the ideal inverse Fourier
matrix is the correct integer moment. The sign of row-column difference
is explicit, including the negative indices in the zero block row. -/
set_option autoImplicit false
namespace Qatlib.FourierMomentBlocksCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FourierResolventCertificateCandidate RootResolventMomentsCandidate
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def amplitude (n : ℕ) (x j : Fin n) : ℂ :=
  (Real.sqrt (n : ℝ) : ℂ)⁻¹*primRoot n^(-((x : ℤ)*(j : ℤ)))

theorem fourier_frame (n : ℕ) (x : Fin n) :
    (fourier (I := I) n)ᴴ*encodingFiber x=prepareLift (amplitude n x) := by
  have hf : encodingFiber (I := I) x=prepareLift (Ket x) := by
    ext ⟨j,i⟩ k
    by_cases hik : i=k <;> simp [encodingFiber,prepareLift,Ket,hik]
  have hq : (fourier (I := I) n)ᴴ=prepareRegister (QFTMatrix n)ᴴ := by
    simp [fourier,prepareRegister,Matrix.conjTranspose_kronecker]
  have hentry (j : Fin n) : (starRingEnd ℂ) (QFTMatrix n x j)=amplitude n x j := by
    rw [qftMatrix_apply,map_mul,map_inv₀,Complex.conj_ofReal,primRoot_conj_zpow]
    rfl
  rw [hq,hf,prepareRegister_mul_prepareLift]
  apply congrArg prepareLift
  funext j
  simp [Matrix.mulVec,dotProduct,Ket,hentry]

theorem amplitude_product (n : ℕ) (hn : 0 < n) (x y j : Fin n) :
    star (amplitude n x j)*amplitude n y j=
      (n : ℂ)⁻¹*primRoot n^((j : ℤ)*((x : ℤ)-(y : ℤ))) := by
  simp only [amplitude,RCLike.star_def,map_mul,map_inv₀,Complex.conj_ofReal,primRoot_conj_zpow,neg_neg]
  calc
    _ = ((Real.sqrt (n : ℝ) : ℂ)⁻¹*(Real.sqrt (n : ℝ) : ℂ)⁻¹)*
        (primRoot n^((x : ℤ)*(j : ℤ))*primRoot n^(-((y : ℤ)*(j : ℤ)))) := by ring
    _ = _ := by
      rw [inv_sqrt_mul_inv_sqrt hn,← zpow_add₀ (primRoot_ne_zero n)]
      congr 2
      ring

theorem fourier_corner (n : ℕ) (hn : 0 < n) (x y : Fin n) (V : Fin n → Matrix I I ℂ) :
    compress (encodingFiber x) (fourier n*select V*(fourier n)ᴴ) (encodingFiber y)=
      (n : ℂ)⁻¹ • ∑ j : Fin n, primRoot n^((j : ℤ)*((x : ℤ)-(y : ℤ))) • V j := by
  have hc : compress (encodingFiber x) (fourier n*select V*(fourier n)ᴴ) (encodingFiber y)=
      compress ((fourier n)ᴴ*encodingFiber x) (select V) ((fourier n)ᴴ*encodingFiber y) := by
    simp only [compress,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hc,fourier_frame,fourier_frame,prepare_select_compress_bilinear]
  simp only [lcuBilinearMatrix,amplitude_product n hn,Finset.smul_sum,smul_smul]

theorem inverse_block (n : ℕ) (hn : 0 < n) (x y : Fin n) (M B : Matrix I I ℂ) :
    compress (encodingFiber x) (inverseUnbalanced n M B) (encodingFiber y)=
      IntegerResolventMomentsCandidate.moment n ((x : ℤ)-(y : ℤ)) M B := by
  rw [inverseUnbalanced,inverseGrid,fourier_corner n hn]
  rfl

theorem cross_fiber_apply (n : ℕ) (x y : Fin n) (V : Matrix (Fin n × I) (Fin n × I) ℂ) (i j : I) :
    compress (encodingFiber x) V (encodingFiber y) i j=V (x,i) (y,j) := by
  simp [compress,Matrix.mul_apply,encodingFiber,Matrix.conjTranspose_apply,Fintype.sum_prod_type,ite_and,apply_ite]

theorem inverse_entry (n : ℕ) (hn : 0 < n) (x y : Fin n) (M B : Matrix I I ℂ) (i j : I) :
    inverseUnbalanced n M B (x,i) (y,j)=
      IntegerResolventMomentsCandidate.moment n ((x : ℤ)-(y : ℤ)) M B i j := by
  simpa only [cross_fiber_apply] using congrFun (congrFun (inverse_block n hn x y M B) i) j

#print axioms fourier_corner
#print axioms inverse_block
end Qatlib.FourierMomentBlocksCandidate
