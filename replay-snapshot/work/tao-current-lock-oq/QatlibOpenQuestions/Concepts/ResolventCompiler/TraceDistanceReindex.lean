module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Qatlib.ActualCareDecodedReferenceCandidate
section
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix


theorem trace_distance_relabel {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (e : I ≃ H) (σ ρ : Matrix I I ℂ) :
    Matrix.traceNorm (relabelGate e σ-relabelGate e ρ)/2=Matrix.traceNorm (σ-ρ)/2 := by
  change Matrix.traceNorm (Matrix.reindex e e (σ-ρ))/2=Matrix.traceNorm (σ-ρ)/2
  rw [diamond_traceNorm_reindex]

end
end Qatlib.ActualCareDecodedReferenceCandidate
