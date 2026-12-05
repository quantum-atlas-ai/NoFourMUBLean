import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalPowerLCU
import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedWordCompiler
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
OQ source-PR candidate. Unit fresh slots do not reset walk work. Their
power-SELECT query is a public spectator/reindex of one controlled walk,
and a compiled initialized controlled-walk body can supply that query.
-/
set_option autoImplicit false
namespace Qatlib.WholeWalkSourceLiftCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FreshPrefixCandidate RationalPrefixCandidate SpectatorQueryLayoutCandidate

def sourceEquiv (m : ℕ) (L H : Type) : (L × (Fin m → Unit)) × (Bool × H) ≃
    L × (Bool × ((Fin m → Unit) × H)) where
  toFun | ((l,f),(b,h)) => (l,(b,(f,h)))
  invFun | (l,(b,(f,h))) => ((l,f),(b,h))
  left_inv _ := rfl
  right_inv _ := rfl

variable {H X L : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype L] [DecidableEq L] {m : ℕ}

omit [Fintype H] [DecidableEq H] in
theorem fresh_unit (a : Fin m) (W : Matrix H H ℂ) :
    freshLift a (parallelOracle (J := Unit) W)=parallelOracle (J := Fin m → Unit) W := by
  ext ⟨f,i⟩ ⟨g,j⟩
  have he : f=g := Subsingleton.elim _ _
  subst g
  simp [freshLift,parallelOracle,select]

theorem source_apply (a : Fin m) (W : Matrix H H ℂ) :
    sourceOracle (L := L) a (parallelOracle (J := Unit) W)=
      (layout (sourceEquiv m L H)).apply (controlOracle W) := by
  rw [sourceOracle,fresh_unit]
  ext ⟨l,b,f,i⟩ ⟨l',d,g,j⟩
  have he : f=g := Subsingleton.elim _ _
  subst g
  cases b <;> cases d <;>
    simp [layout,Wiring.comp,relabelWiring,parallelWiring,relabelGate,Matrix.reindex_apply,
      Matrix.submatrix_apply,sourceEquiv,controlOracle,parallelOracle,select,Matrix.one_apply]

noncomputable def parallelFrame (T : Type) [Fintype T] [DecidableEq T] (F : Matrix X H ℂ) :
    Matrix (T × X) (T × H) ℂ := Matrix.kroneckerMap (· * ·) (1 : Matrix T T ℂ) F

omit [Fintype H] [DecidableEq X] in
theorem parallelFrame_isometry (T : Type) [Fintype T] [DecidableEq T]
    (F : Matrix X H ℂ) (hF : IsIsometry F) : IsIsometry (parallelFrame T F) := by
  have hi : Fᴴ*F=1 := hF
  simp only [IsIsometry,parallelFrame,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,hi,Matrix.one_kronecker_one]

omit [DecidableEq H] [DecidableEq X] in
theorem parallelFrame_transport (T : Type) [Fintype T] [DecidableEq T]
    (F : Matrix X H ℂ) (C : Matrix X X ℂ) (V : Matrix H H ℂ) (he : C*F=F*V) :
    parallelOracle (J := T) C*parallelFrame T F=parallelFrame T F*parallelOracle (J := T) V := by
  simp only [parallelFrame,parallelOracle_eq_kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul,he]

noncomputable def transportFrame (F : Matrix X (Bool × H) ℂ) :
    Matrix ((L × (Fin m → Unit)) × X) (L × (Bool × ((Fin m → Unit) × H))) ℂ :=
  parallelFrame (L × (Fin m → Unit)) F * coordinateFrame (sourceEquiv m L H).symm

theorem transportFrame_isometry (F : Matrix X (Bool × H) ℂ) (hF : IsIsometry F) :
    IsIsometry (transportFrame (L := L) (m := m) F) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (parallelFrame_isometry _ F hF) (coordinateFrame_isometry _)

omit [DecidableEq X] in
theorem lifted_transport (a : Fin m) (F : Matrix X (Bool × H) ℂ)
    (C : Matrix X X ℂ) (W : Matrix H H ℂ) (he : C*F=F*controlOracle W) :
    parallelOracle (J := L × (Fin m → Unit)) C*transportFrame (L := L) F=
      transportFrame F*sourceOracle (L := L) a (parallelOracle (J := Unit) W) := by
  have hp := parallelFrame_transport (L × (Fin m → Unit)) F C (controlOracle W) he
  have hr := coordinateFrame_action (sourceEquiv m L H).symm
    ((layout (sourceEquiv m L H)).apply (controlOracle W))
  have hi : relabelGate (sourceEquiv m L H).symm
      ((layout (sourceEquiv m L H)).apply (controlOracle W))=
        parallelOracle (J := L × (Fin m → Unit)) (controlOracle W) := by
    exact relabelGate_symm (sourceEquiv m L H) _
  rw [hi] at hr
  unfold transportFrame
  rw [source_apply]
  erw [← Matrix.mul_assoc,hp,Matrix.mul_assoc,hr]
  exact (Matrix.mul_assoc _ _ _).symm

#print axioms source_apply
#print axioms lifted_transport
end Qatlib.WholeWalkSourceLiftCandidate
