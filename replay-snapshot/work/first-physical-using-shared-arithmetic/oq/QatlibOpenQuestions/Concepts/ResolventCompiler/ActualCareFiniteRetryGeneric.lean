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

namespace Qatlib.ActualCareFiniteRetryCandidate
section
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
variable {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] {N D : ℕ}

def accept {s : ℕ} (z : (Reg s × Bool) × Bool) : Bool := BinaryPairAcceptanceCandidate.both (z.1.2,z.2)

end
end Qatlib.ActualCareFiniteRetryCandidate
