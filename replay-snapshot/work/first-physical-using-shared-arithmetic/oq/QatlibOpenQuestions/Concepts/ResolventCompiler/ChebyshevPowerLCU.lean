import QatlibOpenQuestions.Concepts.ResolventCompiler.ChebyshevWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalPowerLCU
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
OQ source-PR candidate. The full walk workspace is data for the shared
power SELECT; its fresh K slots have type Unit. Only after all powers
does the signal frame compress the resulting Chebyshev sum. Source
lowering to the original controlled oracle is a separate obligation.
-/
set_option autoImplicit false
namespace Qatlib.ChebyshevPowerLCUCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FreshPrefixCandidate RationalPrefixCandidate Polynomial
open ChebyshevWalkCandidate
open scoped Classical BigOperators

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem unit_corner (W : Matrix H H ℂ) :
    compress (encodingFiber (I := H) ()) (parallelOracle (J := Unit) W)
      (encodingFiber ())=W := by
  ext i j
  rw [compress_encodingFiber_eq]
  rfl

theorem chebyshev_power_consumer {m n : ℕ} (a : Fin m) (degree : Labels n → ℕ)
    (hd : ∀ l, degree l ≤ m) (phase : Labels n → ℂ) (hp : ∀ l, IsPhase (phase l))
    (w : Labels n → ℚ) (hw : ∀ l, 0 ≤ w l) (hmass : 0 < rationalWeightMass w)
    (k : ℕ) (V : Matrix H H ℂ) (hV : V ∈ Matrix.unitaryGroup H ℂ) (hVa : Vᴴ=V)
    (F : Matrix H I ℂ) (hF : IsIsometry F) :
    let W := walk V F
    let cs := rationalPowerWord (K := Unit) (I := H) a degree phase w k
    let O := sourceOracle (L := Labels n) a (parallelOracle (J := Unit) W)
    let R := tagFrame (none : Labels n) (innerFrame (m := m) (I := H) ()) * F
    let T := ∑ l, ((((w l/rationalWeightMass w : ℚ) : ℂ))*phase l) •
      aeval (compress F V F) (Chebyshev.T ℝ (degree l : ℤ))
    WellFormedAdjointCircuit cs ∧ evaluate O cs ∈ Matrix.unitaryGroup _ ℂ ∧
      IsIsometry R ∧ ‖compress R (evaluate O cs) R-T‖ ≤ 64*(n : ℝ)/2^k ∧
      adjointQueryCount cs=m ∧ adjointGateCount cs=2*n+4*m-1 ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=m ∧ adjointGateCount (adjointCircuit cs)=2*n+4*m-1 := by
  dsimp only
  have hwlk : walk V F ∈ Matrix.unitaryGroup H ℂ :=
    (Matrix.unitaryGroup H ℂ).mul_mem (reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hF)) hV
  have h := rational_power_consumer a degree hd phase hp w hw hmass k
    (parallelOracle (J := Unit) (walk V F)) (parallelOracle_unitary hwlk) ()
  dsimp only at h
  rw [unit_corner] at h
  let R := tagFrame (none : Labels n) (innerFrame (m := m) (I := H) ())
  have hr : IsIsometry R := tagFrame_isIsometry _ _ (innerFrame_isometry ())
  have herr := (weight_compress_error F hF _ _).trans h.2.2.1
  have ht : compress F
      (∑ l, ((((w l/rationalWeightMass w : ℚ) : ℂ))*phase l) • (walk V F)^(degree l)) F=
      ∑ l, ((((w l/rationalWeightMass w : ℚ) : ℂ))*phase l) •
        aeval (compress F V F) (Chebyshev.T ℝ (degree l : ℤ)) := by
    simp only [compress,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    change compress F (_ • (walk V F)^(degree l)) F=_
    rw [compress_smul,(power_encoding V hV hVa F hF (degree l)).encoded]
    rfl
  rw [ht] at herr
  have hc : compress F (compress R
      (evaluate (sourceOracle (L := Labels n) a (parallelOracle (J := Unit) (walk V F)))
        (rationalPowerWord (K := Unit) (I := H) a degree phase w k)) R) F=
      compress (R*F)
        (evaluate (sourceOracle (L := Labels n) a (parallelOracle (J := Unit) (walk V F)))
          (rationalPowerWord (K := Unit) (I := H) a degree phase w k)) (R*F) := by
    simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hc] at herr
  exact ⟨h.1,h.2.1,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hr hF,herr,h.2.2.2⟩

#print axioms chebyshev_power_consumer
end Qatlib.ChebyshevPowerLCUCandidate
