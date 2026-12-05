import QatlibOpenQuestions.Concepts.ResolventCompiler.BinaryPairAcceptance
import QatlibOpenQuestions.Concepts.ResolventCompiler.ProjectiveFixedTarget
import QatlibOpenQuestions.Concepts.ResolventCompiler.SequentialActivePostselection

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace Qatlib.ResolventCompiler.ProjectedAcceptedBranch
section
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix


theorem projected_branch {N D : ℕ} (I : Instrument Bool N D)
    (P : Operator D) (hP : IsOrthogonalProjector P) (X : Operator N) :
    P*((SequentialActivePostselectionCandidate.instrument I P hP).coarsen
      BinaryPairAcceptanceCandidate.both).branch true X*P=
      ((SequentialActivePostselectionCandidate.instrument I P hP).coarsen
        BinaryPairAcceptanceCandidate.both).branch true X := by
  simp only [BinaryPairAcceptanceCandidate.true_branch,
    SequentialActivePostselectionCandidate.instrument_def]
  change P*(BinaryProjectiveInstrumentCandidate.instrument P hP).branch true
    (I.branch true X)*P=(BinaryProjectiveInstrumentCandidate.instrument P hP).branch true
      (I.branch true X)
  simp only [ProjectiveFixedTargetCandidate.true_branch]
  calc
    P*(P*I.branch true X*P)*P=(P*P)*I.branch true X*(P*P) := by noncomm_ring
    _=P*I.branch true X*P := by rw [hP.1]

end
end Qatlib.ResolventCompiler.ProjectedAcceptedBranch
