import QatlibOpenQuestions.Concepts.ResolventCompiler.DiagonalSimilarity
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. An explicit similarity for an off-diagonal
two-dimensional sector. The eigenbasis is proof evidence only. -/
set_option autoImplicit false
namespace Qatlib.TwoByTwoSimilarityCandidate
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def sector (a b : ℂ) : Matrix Bool Bool ℂ :=
  fun i j => if i then (if j then 0 else b) else (if j then a else 0)

noncomputable def diagonal (z : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun i : Bool => if i then z else 1)

noncomputable def rightBasis (z : ℂ) : Matrix Bool Bool ℂ := diagonal z*Hadamard
noncomputable def leftBasis (z : ℂ) : Matrix Bool Bool ℂ := Hadamard*diagonal z⁻¹
noncomputable def eigenvalues (lam : ℂ) (i : Bool) : ℂ := if i then -lam else lam

theorem diagonal_inverse (z : ℂ) (hz : z≠0) : diagonal z*diagonal z⁻¹=1 := by
  rw [diagonal,diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  cases i <;> cases j <;> simp [hz]

theorem inverse_pair (z : ℂ) (hz : z≠0) :
    rightBasis z*leftBasis z=1 ∧ leftBasis z*rightBasis z=1 := by
  constructor
  · calc
      _ = diagonal z*(Hadamard*Hadamard)*diagonal z⁻¹ := by
        simp only [rightBasis,leftBasis,Matrix.mul_assoc]
      _ = 1 := by rw [hadamard_mul_self,Matrix.mul_one,diagonal_inverse z hz]
  · exact _root_.mul_eq_one_comm.mp (by
      calc
        rightBasis z*leftBasis z = diagonal z*(Hadamard*Hadamard)*diagonal z⁻¹ := by
          simp only [rightBasis,leftBasis,Matrix.mul_assoc]
        _ = 1 := by rw [hadamard_mul_self,Matrix.mul_one,diagonal_inverse z hz])

theorem sector_diagonal (a b lam : ℂ) (ha : a≠0) (hsq : lam^2=a*b) :
    sector a b*diagonal (lam/a)=diagonal (lam/a)*(lam • PauliX) := by
  ext i j
  cases i <;> cases j <;>
    simp [sector,diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,PauliX,permMatrix]
  · field_simp
  · field_simp
    rw [hsq,mul_comm]

theorem hadamard_eigenvectors (lam : ℂ) :
    (lam • PauliX)*Hadamard=Hadamard*Matrix.diagonal (eigenvalues lam) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Hadamard,eigenvalues,PauliX,permMatrix] <;> ring

theorem similarity (a b lam : ℂ) (ha : a≠0) (hlam : lam≠0) (hsq : lam^2=a*b) :
    sector a b=DiagonalSimilarityCandidate.lift
      (rightBasis (lam/a)) (leftBasis (lam/a)) (eigenvalues lam) := by
  have hpair := inverse_pair (lam/a) (div_ne_zero hlam ha)
  have haction : sector a b*rightBasis (lam/a)=
      rightBasis (lam/a)*Matrix.diagonal (eigenvalues lam) := by
    calc
      _ = (sector a b*diagonal (lam/a))*Hadamard := by
        simp only [rightBasis,Matrix.mul_assoc]
      _ = (diagonal (lam/a)*(lam • PauliX))*Hadamard := by rw [sector_diagonal a b lam ha hsq]
      _ = _ := by
        rw [Matrix.mul_assoc,hadamard_eigenvectors]
        simp only [rightBasis,Matrix.mul_assoc]
  calc
    _ = (sector a b*rightBasis (lam/a))*leftBasis (lam/a) := by
      rw [Matrix.mul_assoc,hpair.1,Matrix.mul_one]
    _ = _ := by rw [haction]; rfl

theorem hadamard_norm : ‖Hadamard‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Hadamard
  rw [hadamard_conjTranspose,hadamard_mul_self,norm_one] at h
  nlinarith [norm_nonneg Hadamard]

theorem diagonal_norm_bound (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖diagonal z‖ ≤ 2 := by
  rw [diagonal,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
  intro i
  cases i <;> simp [hz]

theorem basis_norms (z : ℂ) (hz : ‖z‖ ≤ 2) (hzinv : ‖z⁻¹‖ ≤ 2) :
    ‖rightBasis z‖ ≤ 2 ∧ ‖leftBasis z‖ ≤ 2 := by
  have hd := diagonal_norm_bound z hz
  have hi := diagonal_norm_bound z⁻¹ hzinv
  constructor
  · calc
      _ ≤ ‖diagonal z‖*‖Hadamard‖ := norm_mul_le _ _
      _ ≤ 2 := by rw [hadamard_norm,mul_one]; exact hd
  · calc
      _ ≤ ‖Hadamard‖*‖diagonal z⁻¹‖ := norm_mul_le _ _
      _ ≤ 2 := by rw [hadamard_norm,one_mul]; exact hi

#print axioms inverse_pair
#print axioms similarity
#print axioms basis_norms
end Qatlib.TwoByTwoSimilarityCandidate
