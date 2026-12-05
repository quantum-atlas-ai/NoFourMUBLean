module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedBinaryBranch

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. Decode a real binary successful branch along
an explicitly supplied isometric frame. Nonzero scalar gains, including
negative or complex phases, preserve the decoded pure-state density. -/
set_option autoImplicit false
namespace Qatlib.IsometricBinaryDecodeCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem conditional_density (P : Matrix H H ℂ) (ψ : QState H)
    (E : Matrix H I ℂ) (hE : IsIsometry E) (v : QState I) (b : ℂ)
    (he : ProjectiveBranch P true ψ=b • (E *ᵥ v)) (hs : 0 < ProjectiveBranchMass P true ψ) :
    ∃ φ : QState I, ProjectiveConditionalState P true ψ=some (E *ᵥ φ) ∧
      Normalized φ ∧ outerProduct φ=staticLchsOutputDensity v := by
  have hbranch : ProjectiveBranch P true ψ ≠ 0 := by
    intro hz
    have hp : 0 < MeasureProb (ProjectiveBranch P true ψ) Finset.univ := hs
    simp [hz,MeasureProb,BornProb] at hp
  have hb : b ≠ 0 := by
    intro hz
    apply hbranch
    rw [he,hz,zero_smul]
  have hv : b • v ≠ 0 := by
    intro hz
    apply hbranch
    rw [he,← Matrix.mulVec_smul,hz,Matrix.mulVec_zero]
  have hc := conditionalState_eq_some_of_ne_zero hv
  refine ⟨PostMeasure (b • v) Finset.univ,?_,normalized_of_conditionalState_eq_some hc,?_⟩
  · rw [ProjectiveConditionalState,he,← Matrix.mulVec_smul,
      Qatlib.Concepts.BlockEncoding.Postselection.Encoding.IsIsometry.conditionalState_mulVec hE,
      hc,Option.map_some]
  · rw [PreparedBinaryBranchCandidate.postmeasure_density,static_lchs_output_density_smul v b hb]

#print axioms conditional_density
end Qatlib.IsometricBinaryDecodeCandidate
