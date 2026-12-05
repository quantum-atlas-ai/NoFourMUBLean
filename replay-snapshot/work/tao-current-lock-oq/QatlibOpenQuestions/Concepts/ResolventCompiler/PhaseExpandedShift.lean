import QatlibOpenQuestions.Concepts.ResolventCompiler.CompiledFourArmShift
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
/-! OQ source-PR candidate. Expand the known Z phase inside the four-arm
shift into its actual list of arm1-controlled factors. The retained
label signs and both predicate gates remain paid. Local realization of
those controlled known factors is a separate elementary-gate obligation. -/
set_option autoImplicit false
namespace Qatlib.PhaseExpandedShiftCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FourArmShiftWordCandidate

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def phaseFactor (Z : Matrix H H ℂ) : Matrix (Fin 4 × (Bool × H)) (Fin 4 × (Bool × H)) ℂ :=
  select (fun j : Fin 4 => if j=1 then parallelOracle (J := Bool) Z else 1)

omit [Fintype H] in
theorem phaseFactor_one : phaseFactor (1 : Matrix H H ℂ)=1 := by
  simp only [phaseFactor,parallelOracle,parallel_select_one,ite_self]

theorem phaseFactor_mul (Z V : Matrix H H ℂ) : phaseFactor (Z*V)=phaseFactor Z*phaseFactor V := by
  unfold phaseFactor
  rw [parallel_select_mul]
  apply congrArg Qatlib.Concepts.BlockEncoding.LCU.select
  funext j
  by_cases h : j=1
  · simp only [h,ite_true]
    exact (parallelWiring Bool).mul Z V
  · simp [h]

theorem phaseFactor_unitary (Z : Matrix H H ℂ) (hZ : Z ∈ Matrix.unitaryGroup H ℂ) :
    phaseFactor Z ∈ Matrix.unitaryGroup _ ℂ := by
  apply Qatlib.Concepts.BlockEncoding.LCU.select_unitary
  intro j
  by_cases h : j=1 <;> simp [h,parallelOracle_unitary hZ]

theorem phaseFactor_prod (gs : List (Matrix H H ℂ)) : (gs.map phaseFactor).prod=phaseFactor gs.prod := by
  induction gs with
  | nil => simp [phaseFactor_one]
  | cons G gs ih => simp only [List.map_cons,List.prod_cons,ih,phaseFactor_mul]

theorem phase_split (Z : Matrix H H ℂ) :
    select (phase (1 : Matrix H H ℂ))*phaseFactor Z=select (phase Z) := by
  rw [phaseFactor,parallel_select_mul]
  apply congrArg Qatlib.Concepts.BlockEncoding.LCU.select
  funext j
  fin_cases j
  · change 1*(if (0 : Fin 4)=1 then parallelOracle (J := Bool) Z else 1)=1
    norm_num
  · change (-parallelOracle (J := Bool) (1 : Matrix H H ℂ))*
      (if (1 : Fin 4)=1 then parallelOracle (J := Bool) Z else 1)= -parallelOracle (J := Bool) Z
    simp [parallelOracle,parallel_select_one]
  · change 1*(if (2 : Fin 4)=1 then parallelOracle (J := Bool) Z else 1)=1
    rw [if_neg (by decide)]
    simp
  · change (-1)*(if (3 : Fin 4)=1 then parallelOracle (J := Bool) Z else 1)= -1
    rw [if_neg (by decide)]
    simp

noncomputable def phaseWord (gs : List (Matrix H H ℂ)) : List (AdjointStep (Fin 4 × (Bool × H))) :=
  gs.map (fun G => .gate (phaseFactor G))

theorem phaseWord_evaluate (O : Matrix (Fin 4 × (Bool × H)) (Fin 4 × (Bool × H)) ℂ)
    (gs : List (Matrix H H ℂ)) : evaluate O (phaseWord gs)=phaseFactor gs.prod := by
  induction gs with
  | nil => simp [phaseWord,evaluate,phaseFactor_one]
  | cons G gs ih =>
    simp only [phaseWord,List.map_cons,evaluate,instructionMatrix,List.prod_cons] at ih ⊢
    rw [ih,phaseFactor_mul]

theorem phaseWord_wellFormed (gs : List (Matrix H H ℂ))
    (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup H ℂ) : WellFormedAdjointCircuit (phaseWord gs) := by
  induction gs with
  | nil => simp [phaseWord]
  | cons G gs ih =>
    exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
      ⟨phaseFactor_unitary G (hgs G (by simp)),ih (fun V hV => hgs V (by simp [hV]))⟩

omit [Fintype H] in
theorem phaseWord_counts (gs : List (Matrix H H ℂ)) :
    adjointQueryCount (phaseWord gs)=0 ∧ adjointGateCount (phaseWord gs)=gs.length := by
  induction gs with
  | nil => simp [phaseWord,adjointQueryCount,adjointGateCount]
  | cons G gs ih =>
    simp only [phaseWord,List.map_cons,adjointQueryCount,adjointGateCount,List.length_cons] at ih ⊢
    omega

noncomputable def program (gs : List (Matrix H H ℂ)) : List (AdjointStep (Fin 4 × (Bool × H))) :=
  [.gate (prepareRegister FourArmShiftCandidate.preparation)ᴴ,.gate (select (phase (1 : Matrix H H ℂ)))]++
    phaseWord gs++[.gate (select predicate),.forward,.gate (select predicate),
      .gate (prepareRegister FourArmShiftCandidate.preparation)]

theorem program_evaluate (O : Matrix (Fin 4 × (Bool × H)) (Fin 4 × (Bool × H)) ℂ)
    (gs : List (Matrix H H ℂ)) : evaluate O (program gs)=evaluate O (FourArmShiftWordCandidate.program gs.prod) := by
  simp only [program,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,phaseWord_evaluate,
    FourArmShiftWordCandidate.program]
  rw [Matrix.mul_assoc _ (select (phase (1 : Matrix H H ℂ))),phase_split]
  simp only [Matrix.mul_assoc]

theorem program_wellFormed (gs : List (Matrix H H ℂ))
    (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup H ℂ) : WellFormedAdjointCircuit (program gs) := by
  have h := FourArmShiftWordCandidate.program_wellFormed (1 : Matrix H H ℂ) (Submonoid.one_mem _)
  simp only [FourArmShiftWordCandidate.program,WellFormedAdjointCircuit.gate_cons_iff,
    WellFormedAdjointCircuit.forward_cons_iff,WellFormedAdjointCircuit.nil,and_true] at h
  have hleft : WellFormedAdjointCircuit
      [.gate (prepareRegister FourArmShiftCandidate.preparation)ᴴ,.gate (select (phase (1 : Matrix H H ℂ)))] := by
    simp only [WellFormedAdjointCircuit.gate_cons_iff,WellFormedAdjointCircuit.nil,and_true]
    exact ⟨h.1,h.2.1⟩
  have hright : WellFormedAdjointCircuit
      [.gate (select (predicate (H := H))),.forward,.gate (select predicate),
        .gate (prepareRegister FourArmShiftCandidate.preparation)] := by
    simp only [WellFormedAdjointCircuit.gate_cons_iff,WellFormedAdjointCircuit.forward_cons_iff,
      WellFormedAdjointCircuit.nil,and_true]
    exact h.2.2
  exact (hleft.append (phaseWord_wellFormed gs hgs)).append hright

omit [Fintype H] in
theorem program_counts (gs : List (Matrix H H ℂ)) :
    adjointQueryCount (program gs)=1 ∧ adjointGateCount (program gs)=5+gs.length ∧
      adjointQueryCount (adjointCircuit (program gs))=1 ∧
      adjointGateCount (adjointCircuit (program gs))=5+gs.length := by
  have h := phaseWord_counts gs
  simp [program,h.1,h.2,adjointQueryCount,adjointGateCount]
  omega

#print axioms program_evaluate
#print axioms program_wellFormed
#print axioms program_counts
end Qatlib.PhaseExpandedShiftCandidate
