import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedRationalBody
import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedPortBudget
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteFinishedWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.CompletedSignalStability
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
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MergedFinitePortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral MergedLCUTableCandidate MergedRationalBodyCandidate
open MergedPortBudgetCandidate FiniteInverseCorrectionCandidate FiniteFinishedWordCandidate
open RationalPrefixCandidate RationalSqrtTableCandidate FiniteScaleEightCandidate
open CompletedSignalStabilityCandidate
open scoped Matrix.Norms.L2Operator

local instance slotsDecidableEq (m : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Fin m → K) := Fintype.decidablePiFintype

abbrev Port (p : ℕ) (K I : Type) :=
  Bool × Total (m := totalDegree p) (n := totalDegree p+2) (K := K) (I := I)

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

def anchor (p : ℕ) : Fin (totalDegree p) :=
  ⟨0,by rw [totalDegree_formula]; positivity⟩

noncomputable def baseFrame (p : ℕ) (seed : K) :
    Matrix (Total (m := totalDegree p) (n := totalDegree p+2) (K := K) (I := I)) I ℂ :=
  tagFrame (none : Labels (totalDegree p+2)) (innerFrame (m := totalDegree p) (I := I) seed)

noncomputable def frame (p : ℕ) (seed : K) : Matrix (Port p K I) I ℂ := scaleEightFrame (baseFrame p seed)

noncomputable def finish (p : ℕ) (S : Matrix I I ℂ) : Matrix (Port p K I) (Port p K I) ℂ :=
  parallelOracle (J := Bool) (parallelOracle (J := Labels (totalDegree p+2))
    (parallelOracle (J := Bool) (parallelOracle (J := Fin (totalDegree p) → K) S)))

theorem finish_unitary (p : ℕ) (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    finish (K := K) p S ∈ Matrix.unitaryGroup (Port p K I) ℂ :=
  parallelOracle_unitary (parallelOracle_unitary (parallelOracle_unitary (parallelOracle_unitary hS)))

theorem finish_frame (p : ℕ) (S : Matrix I I ℂ) (seed : K) :
    finish (K := K) p S*frame p seed=frame p seed*S := by
  dsimp only [frame,baseFrame]
  rw [scaleEightFrame_tag,finish,innerFrame,← tagFrame_one]
  erw [tag_parallel_all,tag_parallel_all,tag_parallel_all,tag_parallel_all]
  erw [← tag_frame_all,← tag_frame_all,← tag_frame_all,← tag_frame_all]
  rw [Matrix.one_mul,Matrix.mul_one]

noncomputable def program (γ : ℚ) (p : ℕ) (seed : K) (S : Matrix I I ℂ) :
    List (AdjointStep (Port p K I)) :=
  let W := mergedWord (K := K) (I := I) γ (correctionOrder p) (sqrtOrder p) (anchor p) (precision p)
  AdjointStep.gate (finish p S) :: finiteAmplify (baseFrame p seed) W (precision p+6) (precision p)

noncomputable def query (p : ℕ) (U : Matrix (K × I) (K × I) ℂ) : Matrix (Port p K I) (Port p K I) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ)
    (FreshPrefixCandidate.sourceOracle (L := Labels (totalDegree p+2)) (anchor p) U)

theorem frame_isometry (p : ℕ) (seed : K) : IsIsometry (frame (I := I) p seed) :=
  scaleEightFrame_isometry _ (tagFrame_isIsometry _ _ (innerFrame_isometry seed))

/-- Finite data and the actual merged word yield both initialized directions.
The supplied complete source U encodes B; expanding U to the original raw
controlled source is the next separate compiler obligation. -/
theorem finite_port (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (B : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding B U (encodingFiber seed) (encodingFiber seed))
    (hB : B.IsHermitian) (hZn : ‖correctionMatrix γ (correctionOrder p) B‖ ≤ 5/8)
    (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    let T := completed (correctionMatrix γ (correctionOrder p) B)
    WellFormedAdjointCircuit (program γ p seed S) ∧
      ‖evaluate (query p U) (program γ p seed S)*frame (I := I) p seed-frame p seed*(S*T)‖ ≤
        (3/4 : ℝ)*(1/2)^p ∧
      ‖evaluate (query p U) (adjointCircuit (program γ p seed S))*frame (I := I) p seed-
        frame p seed*(Tᴴ*Sᴴ)‖ ≤ (3/4 : ℝ)*(1/2)^p ∧
      adjointQueryCount (program γ p seed S)=27*totalDegree p ∧
      adjointGateCount (program γ p seed S)=162*totalDegree p+161 ∧
      adjointQueryCount (adjointCircuit (program γ p seed S))=27*totalDegree p ∧
      adjointGateCount (adjointCircuit (program γ p seed S))=162*totalDegree p+161 := by
  try dsimp only
  let W := mergedWord (K := K) (I := I) γ (correctionOrder p) (sqrtOrder p) (anchor p) (precision p)
  let O := FreshPrefixCandidate.sourceOracle (L := Labels (totalDegree p+2)) (anchor p) U
  let R := baseFrame (I := I) p seed
  let T := completed (correctionMatrix γ (correctionOrder p) B)
  have hb := actual_merged_body γ hγ (correctionOrder p) (sqrtOrder p)
    (by dsimp [sqrtOrder]; omega) (precision p) B U seed henc hB hZn
  try dsimp only at hb
  have hO := FreshPrefixCandidate.sourceOracle_unitary (L := Labels (totalDegree p+2))
    (anchor p) henc.unitary
  have h := finite_finished_word O hO R W hb.1 T S hb.2.2.1 hS (finish p S)
    (finish_unitary p S hS) (finish_frame p S seed)
    ((25/64 : ℝ)^(sqrtOrder p+1)+512*((totalDegree p+2 : ℕ) : ℝ)/2^(precision p))
    hb.2.1 (precision p+6) (precision p)
  try dsimp only at h
  have hq : adjointQueryCount (program γ p seed S)=27*totalDegree p := by
    have hq' : adjointQueryCount (program γ p seed S)=27*adjointQueryCount W := h.2.2.2.1
    have hbaseq : adjointQueryCount W=totalDegree p := hb.2.2.2.1
    exact hq'.trans (congrArg (fun n : ℕ => 27*n) hbaseq)
  have hg : adjointGateCount (program γ p seed S)=162*totalDegree p+161 := by
    have hg' : adjointGateCount (program γ p seed S)=27*adjointGateCount W+80 := h.2.2.2.2.1
    have hbaseg : adjointGateCount W=6*totalDegree p+3 := hb.2.2.2.2
    rw [hg',hbaseg]
    ring
  exact ⟨h.1,h.2.1.trans (full_budget p),h.2.2.1.trans (full_budget p),hq,hg,
    by simpa using! hq,by simpa using! hg⟩

#print axioms finite_port
end Qatlib.MergedFinitePortCandidate
