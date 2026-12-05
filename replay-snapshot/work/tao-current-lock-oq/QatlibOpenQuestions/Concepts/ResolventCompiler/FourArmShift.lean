import QatlibOpenQuestions.Concepts.ResolventCompiler.AffineMapWord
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
OQ source-PR candidate. Four fixed rational amplitudes use cancelling dummy
arms to implement (I-Z M)/4 from an M corner at scale25/9. This file proves
the known PREP and ideal LCU target; the actual controlled-source compiler
is a separate bridge, not a free SELECT assumption.
-/
set_option autoImplicit false
namespace Qatlib.FourArmShiftCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def preparation : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1/2,5/6,1/6,1/6],![5/6,-7/18,-5/18,-5/18],
    ![1/6,-5/18,17/18,-1/18],![1/6,-5/18,-1/18,17/18]]

noncomputable def amplitude : Fin 4 → ℂ := ![1/2,5/6,1/6,1/6]

theorem preparation_unitary : preparation ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  change (∑ k : Fin 4, star (preparation k i)*preparation k j)=if i=j then 1 else 0
  fin_cases i <;> fin_cases j <;>
    norm_num [preparation,Fin.sum_univ_succ,map_ofNat]

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem preparation_frame : prepareRegister (I := H) preparation*encodingFiber (0 : Fin 4)=prepareLift amplitude := by
  have hf : encodingFiber (I := H) (0 : Fin 4)=prepareLift (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 4)) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [hf]
  erw [prepareRegister_mul_prepareLift]
  congr 1
  funext b
  fin_cases b <;> norm_num [preparation,amplitude,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,Fin.sum_univ_succ]

noncomputable def branch (Z U : Matrix H H ℂ) (l : Fin 4) : Matrix H H ℂ :=
  ![1,-(Z*U),1,-1] l

noncomputable def ideal (Z U : Matrix H H ℂ) : Matrix (Fin 4 × H) (Fin 4 × H) ℂ :=
  (prepareRegister preparation)ᴴ*select (branch Z U)*prepareRegister preparation

theorem prepared_corner (V : Fin 4 → Matrix H H ℂ) :
    compress (encodingFiber (0 : Fin 4))
      ((prepareRegister preparation)ᴴ*select V*prepareRegister preparation) (encodingFiber (0 : Fin 4))=
      (1/4 : ℝ) • V 0+(25/36 : ℝ) • V 1+(1/36 : ℝ) • V 2+(1/36 : ℝ) • V 3 := by
  have he : compress (encodingFiber (0 : Fin 4))
      ((prepareRegister preparation)ᴴ*select V*prepareRegister preparation) (encodingFiber (0 : Fin 4))=
      compress (prepareLift amplitude) (select V) (prepareLift amplitude) := by
    rw [← preparation_frame]
    simp only [compress]
    erw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [he,prepare_select_compress]
  ext i j
  norm_num [lcuMatrix,amplitude,Fin.sum_univ_succ,Matrix.smul_apply,Complex.real_smul,map_ofNat]
  simp only [show Fin.succ (2 : Fin 3)=(3 : Fin 4) by decide,add_assoc]

theorem fiber_corner (Z U : Matrix H H ℂ) :
    compress (encodingFiber (0 : Fin 4)) (ideal Z U) (encodingFiber (0 : Fin 4))=
      (1/4 : ℝ) • (1 : Matrix H H ℂ)-(25/36 : ℝ) • (Z*U) := by
  have he : compress (encodingFiber (0 : Fin 4)) (ideal Z U) (encodingFiber (0 : Fin 4))=
      compress (prepareLift amplitude) (select (branch Z U)) (prepareLift amplitude) := by
    rw [← preparation_frame]
    simp only [compress,ideal]
    erw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [he,prepare_select_compress]
  ext i j
  norm_num [lcuMatrix,branch,amplitude,Fin.sum_univ_succ,Matrix.smul_apply,Complex.real_smul,map_ofNat]
  ring

theorem ideal_corner (Z U : Matrix H H ℂ) (F : Matrix H I ℂ) (hF : IsIsometry F)
    (Z₀ M : Matrix I I ℂ) (hZ : Fᴴ*Z=Z₀*Fᴴ)
    (hM : compress F U F=(9/25 : ℝ) • M) :
    compress (tagFrame (0 : Fin 4) F) (ideal Z U) (tagFrame (0 : Fin 4) F)=
      (1/4 : ℝ) • ((1 : Matrix I I ℂ)-Z₀*M) := by
  have hf : prepareLift (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 4))=encodingFiber (I := H) (0 : Fin 4) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  have hi : Fᴴ*F=1 := hF
  have hc : compress F (Z*U) F=Z₀*compress F U F := by
    simp only [compress,← Matrix.mul_assoc,hZ]
  rw [compress_tagFrame,hf,fiber_corner]
  change compress F ((1/4 : ℝ) • 1-(25/36 : ℝ) • (Z*U)) F=_
  have he : compress F ((1/4 : ℝ) • 1-(25/36 : ℝ) • (Z*U)) F=
      (1/4 : ℝ) • 1-(25/36 : ℝ) • compress F (Z*U) F := by
    simp only [compress,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hi]
  rw [he,hc,hM,Matrix.mul_smul,smul_smul]
  norm_num
  module

#print axioms preparation_unitary
#print axioms ideal_corner
end Qatlib.FourArmShiftCandidate
