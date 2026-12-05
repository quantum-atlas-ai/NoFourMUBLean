import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedFreshKnownFactor
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
/-! OQ source-PR candidate. An explicit list of s predicate-controlled
Hadamards uses s fresh flags and gives amplitude2^(-s/2) on the picked
data sector. It is not charged as one unexplained dense contraction. -/
set_option autoImplicit false
namespace Qatlib.DyadicHadamardFactorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FramedFreshKnownFactorCandidate

variable {K I H : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H]
open scoped Matrix.Norms.L2Operator

noncomputable def conditional (pick : I → Bool) (V : Matrix K K ℂ) : Matrix (K × I) (K × I) ℂ :=
  relabelGate (Equiv.prodComm I K) (select (fun i : I => if pick i then V else 1))

theorem conditional_unitary (pick : I → Bool) (V : Matrix K K ℂ) (hV : V ∈ Matrix.unitaryGroup K ℂ) :
    conditional pick V ∈ Matrix.unitaryGroup _ ℂ := by
  apply relabelGate_mem_unitary
  apply Qatlib.Concepts.BlockEncoding.LCU.select_unitary
  intro i
  cases pick i <;> simp [hV]

theorem conditional_one (pick : I → Bool) : conditional pick (1 : Matrix K K ℂ)=1 := by
  unfold conditional
  simp only [ite_self,parallel_select_one,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

theorem conditional_mul (pick : I → Bool) (U V : Matrix K K ℂ) :
    conditional pick (U*V)=conditional pick U*conditional pick V := by
  unfold conditional
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,parallel_select_mul]
  congr 1
  apply congrArg Qatlib.Concepts.BlockEncoding.LCU.select
  funext i
  cases pick i <;> simp

theorem conditional_prod (pick : I → Bool) (gs : List (Matrix K K ℂ)) :
    (gs.map (conditional pick)).prod=conditional pick gs.prod := by
  induction gs with
  | nil => simp [conditional_one]
  | cons G gs ih => simp only [List.map_cons,List.prod_cons,ih,conditional_mul]

noncomputable def gates (s : ℕ) (pick : I → Bool) : List (Matrix (Reg s × I) (Reg s × I) ℂ) :=
  ((localHadamard s).reverse.map localGateMatrix).map (conditional pick)

theorem gates_product (s : ℕ) (pick : I → Bool) : (gates s pick).prod=conditional pick (HadamardN s) := by
  rw [gates,conditional_prod,← localProgramMatrix_eq_reverse_prod,localProgramMatrix_localHadamard]

omit [Fintype I] in
theorem gates_length (s : ℕ) (pick : I → Bool) : (gates s pick).length=s := by
  simp [gates,localHadamard_length]

theorem gates_unitary (s : ℕ) (pick : I → Bool) :
    ∀ G ∈ gates s pick, G ∈ Matrix.unitaryGroup _ ℂ := by
  intro G hG
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hG
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hV
  exact conditional_unitary pick _ (localGateMatrix_unitary g)

noncomputable def attenuation (s : ℕ) : ℝ := (Real.sqrt 2)⁻¹^s
noncomputable def factor (s : ℕ) (pick : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if pick i then (attenuation s : ℂ) else 1)

theorem attenuation_identity (s : ℕ) : attenuation s=(Real.sqrt ((2 : ℝ)^s))⁻¹ := by
  rw [attenuation,inv_pow,sqrt_two_pow]

theorem gates_corner (s : ℕ) (pick : I → Bool) :
    compress (encodingFiber (ZeroStr s)) (gates s pick).prod (encodingFiber (ZeroStr s))=factor s pick := by
  rw [gates_product]
  ext i j
  rw [compress_encodingFiber_eq]
  by_cases hij : i=j
  · subst j
    cases hp : pick i <;>
      simp [conditional,factor,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,select,hp,
        hadamardN_apply_zero_right,attenuation]
  · simp [conditional,factor,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,select,hij]

theorem factor_contraction (s : ℕ) (pick : I → Bool) : ‖factor s pick‖ ≤ 1 := by
  have hsq : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have h0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have h1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  rw [factor,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  cases hp : pick i
  · simp
  · simp only [ite_true,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by unfold attenuation; positivity)]
    exact pow_le_one₀ h0 h1

theorem factor_words (s : ℕ) (pick : I → Bool)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F) :
    let O := parallelOracle (J := Reg s) Q
    let R := tagFrame (ZeroStr s) F
    let A := compress F (evaluate Q body) F
    let right := rightProgram F (gates s pick) body
    let left := leftProgram F (gates s pick) body
    WellFormedAdjointCircuit right ∧ WellFormedAdjointCircuit left ∧
      ProjectedUnitaryEncoding (A*factor s pick) (evaluate O right) R R ∧
      ProjectedUnitaryEncoding (factor s pick*A) (evaluate O left) R R ∧
      adjointQueryCount right=adjointQueryCount body ∧ adjointQueryCount left=adjointQueryCount body ∧
      adjointGateCount right=adjointGateCount body+s ∧ adjointGateCount left=adjointGateCount body+s := by
  have h := factors_consumer Q hQ body hb F hF (ZeroStr s) (gates s pick) (gates_unitary s pick)
  try dsimp only at h ⊢
  rw [gates_corner,gates_length] at h
  exact h

#print axioms gates_corner
#print axioms factor_contraction
#print axioms factor_words
end Qatlib.DyadicHadamardFactorCandidate
