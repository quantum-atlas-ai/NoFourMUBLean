import Mathlib.Analysis.CStarAlgebra.Matrix
import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualCareFiniteRetryGeneric
import QatlibOpenQuestions.Concepts.ResolventCompiler.BinaryPairAcceptance
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInitializedLoop
import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshReceiptProjection
import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedReceiptConsumer
import QatlibOpenQuestions.Concepts.ResolventCompiler.MixedReceiptErasure
import QatlibOpenQuestions.Concepts.ResolventCompiler.PubliclyInitializedInstrument

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

namespace Qatlib.ActualCareRetryReferenceCandidate
section
open scoped Matrix.Norms.L2Operator ENNReal
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open scoped ENNReal


def Result {s N D : ℕ} (I : Instrument ((Reg s × Bool) × Bool) N D) (j₀ : Fin N)
    (cost : ((Reg s × Bool) × Bool) → ℕ) (B fuel setup : ℕ) (ρ : ClockDensity D)
    (P target : Operator D) (η : ℝ) (μ failure : ℝ≥0∞) : Prop :=
  let run := Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge setup (InitializedReceiptConsumerCandidate.receipts I j₀ ActualCareFiniteRetryCandidate.accept cost fuel ρ)
  let R := FiniteInitializedLoopCandidate.instrument
    (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen ActualCareFiniteRetryCandidate.accept) j₀) fuel
  Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.expectedCost run ≤ setup+392*μ ∧
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (FreshReceiptProjectionCandidate.resultMap run (FreshReceiptProjectionCandidate.erase Prod.fst))
      (fun z => z.1=none) ≤ failure ∧
    ∃ hs : 0 < instrumentProb R ρ.val true,
      MixedReceiptErasureCandidate.eraseLabels (PubliclyInitializedInstrumentCandidate.instrument I j₀)
        ActualCareFiniteRetryCandidate.accept cost B fuel ρ.val=R.branch true ρ.val ∧
      P*R.conditionalState ρ.val true hs*P=R.conditionalState ρ.val true hs ∧
      Matrix.traceNorm (R.conditionalState ρ.val true hs-target)/2 ≤ η

end
end Qatlib.ActualCareRetryReferenceCandidate
