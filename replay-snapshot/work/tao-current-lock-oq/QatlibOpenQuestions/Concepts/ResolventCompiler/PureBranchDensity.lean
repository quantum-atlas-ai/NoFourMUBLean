import QatlibOpenQuestions.Concepts.ResolventCompiler.IsometricBinaryDecode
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

/-! OQ local candidate. Rectangular density transport on the actual
finite work/data carriers. This is the generic-index version needed to
retain the frame embedding in a Fin-indexed sampled instrument. -/
set_option autoImplicit false
namespace Qatlib.PureBranchDensityCandidate
open Matrix

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

omit [Fintype H] [DecidableEq H] [DecidableEq I] in
theorem outer_image (E : Matrix H I ℂ) (v : QState I) :
    outerProduct (E *ᵥ v)=E*outerProduct v*Eᴴ := by
  have hv (i : H) : (E *ᵥ v) i=∑ x : I, E i x*v x := rfl
  ext i j
  simp only [outerProduct_apply,hv,map_sum,map_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,starRingEnd_apply]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

#print axioms outer_image
end Qatlib.PureBranchDensityCandidate
