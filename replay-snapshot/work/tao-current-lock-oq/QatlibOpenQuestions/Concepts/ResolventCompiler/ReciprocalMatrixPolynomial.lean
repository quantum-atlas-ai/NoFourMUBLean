module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalChebyshevData
public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-! OQ source-PR candidate: the literal Chebyshev sum consumed by the source
word is the same real polynomial whose scalar error was proved. -/
set_option autoImplicit false
namespace Qatlib.ReciprocalMatrixPolynomialCandidate
open Matrix Polynomial ReciprocalChebyshevDataCandidate
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

theorem polynomial_aeval (A : Matrix I I ℂ) (b J : ℕ) :
    aeval A (polynomial b J)=∑ j : Fin (J+1), (coefficient b j.val : ℂ) •
      aeval A (Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ)) := by
  let f : ℕ → Matrix I I ℂ := fun j => (coefficient b j : ℂ) •
    aeval A (Chebyshev.T ℝ ((2*j+1 : ℕ) : ℤ))
  calc
    _ = ∑ j ∈ Finset.range (J+1), f j := by
      simp only [polynomial,map_sum,map_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
      ext i k
      simp [f,Matrix.smul_apply,Complex.real_smul]
    _ = _ := (Fin.sum_univ_eq_sum_range f (J+1)).symm

theorem normalized_sum (A : Matrix I I ℂ) (b J : ℕ) :
    (∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      aeval A (Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ)))=
      (mass b J : ℂ)⁻¹ • aeval A (polynomial b J) := by
  rw [polynomial_aeval,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem normalized_sum_real (A : Matrix I I ℂ) (b J : ℕ) :
    (∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      aeval A (Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ)))=
      (mass b J : ℝ)⁻¹ • aeval A (polynomial b J) := by
  rw [normalized_sum]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]

#print axioms normalized_sum
#print axioms normalized_sum_real
end Qatlib.ReciprocalMatrixPolynomialCandidate
