import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalCoefficientData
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
namespace Qatlib.ActualCorrectionDataCandidate
open Polynomial Finset RationalCoefficientDataCandidate GainCalibrationCandidate
open FiniteInverseCorrectionCandidate
open scoped BigOperators

/-- Share one calibration and one finite coefficient array before materializing
the complete sparse-polynomial vector. The last counter remains calibration
bracket comparisons only; the mask loops and arithmetic are additional work. -/
def correctionPacket (γ : ℚ) (J : ℕ) : (ℚ × ℚ) × Data (2*J+1) × ℕ :=
  let packet := coefficientPacket γ J
  let values := packet.2.1.toArray
  let data := Vector.ofFn (fun k : Fin (2*J+1+1) =>
    ∑ n ∈ range (J+1),(if k.val=2*n+1 then values[n]?.getD 0 else 0))
  (packet.1,data,packet.2.2)

theorem correctionPacket_pair (γ : ℚ) (J : ℕ) :
    (correctionPacket γ J).1=(calibrationData γ).1 := by
  simp only [correctionPacket,coefficientPacket_values]

theorem correctionPacket_count (γ : ℚ) (J : ℕ) : (correctionPacket γ J).2.2=40 := by
  simp only [correctionPacket,coefficientPacket_values]

theorem correctionPacket_represents (γ : ℚ) (J : ℕ) :
    Represents (2*J+1) (correctionPacket γ J).2.1 (correctionPolyQ γ J) := by
  intro m
  simp only [correctionPolyQ,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ 2*J+1
  · simp only [coeffAt,dif_pos hm,correctionPacket,coefficientPacket_values,Vector.getElem_ofFn]
    apply sum_congr rfl
    intro n hn
    have hnj : n < J+1 := mem_range.mp hn
    simp only [List.getElem?_toArray,List.getElem?_ofFn,hnj,dif_pos,Option.getD_some]
  · rw [coeffAt,dif_neg hm]
    symm
    apply sum_eq_zero
    intro n hn
    have hnj : n < J+1 := mem_range.mp hn
    have he : m≠2*n+1 := by omega
    simp [he]

#print axioms correctionPacket_represents
end Qatlib.ActualCorrectionDataCandidate
