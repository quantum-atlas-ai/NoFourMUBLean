module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteRootPolynomial

@[expose] public section

open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. One genuine inverse of I-M^n gives every
shifted inverse and its exact finite Fourier moments. These are ideal
certificate matrices, not new input oracles or uncharged circuit gates. -/
set_option autoImplicit false
namespace Qatlib.RootResolventMomentsCandidate
open Matrix FiniteRootPolynomialCandidate
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def inverseBlock (n : ℕ) (j : Fin n) (M B : Matrix I I ℂ) : Matrix I I ℂ :=
  polynomial n (rootPhase n j) M*B

theorem inverse_pair (n : ℕ) (hn : 0 < n) (j : Fin n) (M B : Matrix I I ℂ)
    (hB : (1-M^n)*B=1) :
    (1-rootPhase n j • M)*inverseBlock n j M B=1 ∧
      inverseBlock n j M B*(1-rootPhase n j • M)=1 := by
  have h : (1-rootPhase n j • M)*inverseBlock n j M B=1 := by
    rw [inverseBlock,← Matrix.mul_assoc,polynomial_left n _ M (rootPhase_pow n hn j),hB]
  exact ⟨h,_root_.mul_eq_one_comm.mp h⟩

theorem moment (n : ℕ) (hn : 0 < n) (m : Fin n) (M B : Matrix I I ℂ) :
    (n : ℂ)⁻¹ • (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ)) • inverseBlock n j M B)=M^m.val*B := by
  have hs : (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ)) • inverseBlock n j M B)=
      (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ)) • polynomial n (rootPhase n j) M)*B := by
    simp only [inverseBlock,Matrix.sum_mul,Matrix.smul_mul]
  rw [hs,← Matrix.smul_mul,normalized_moment n hn m M]

theorem zero_moment (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) :
    (n : ℂ)⁻¹ • (∑ j : Fin n, inverseBlock n j M B)=B := by
  simpa using moment n hn ⟨0,hn⟩ M B

#print axioms inverse_pair
#print axioms moment
#print axioms zero_moment
end Qatlib.RootResolventMomentsCandidate
