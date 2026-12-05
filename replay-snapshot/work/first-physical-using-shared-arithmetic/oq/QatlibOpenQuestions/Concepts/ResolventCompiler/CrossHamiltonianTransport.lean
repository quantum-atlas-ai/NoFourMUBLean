import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossUnitaryTransport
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
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Lift the SVD coordinate change through the
same balanced paired drift and Gram term. The Gram corner is unchanged
because the change preserves parity and is identical on both outer
Hamiltonian branches. No coordinate change is inserted as a gate. -/
set_option autoImplicit false
namespace Qatlib.CrossHamiltonianTransportCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation SharedSkewDriftCandidate
open FiniteBalanceFactorsCandidate SkewOddCrossBlockCandidate CrossUnitaryTransportCandidate

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def hamiltonian (c : ℚ) (N : Matrix (Bool × J) (Bool × J) ℂ) :
    Matrix (Bool × (Bool × J)) (Bool × (Bool × J)) ℂ :=
  paired (balanceMatrix c Prod.fst*N*inverseBalanceMatrix c Prod.fst)+
    (c : ℝ) • KnownGramPortCandidate.block Prod.fst

omit [Fintype J] [DecidableEq J] in
theorem basis_adjoint (U V : Matrix J J ℂ) : (basis U V)ᴴ=basis Uᴴ Vᴴ := by
  rw [basis,parallel_select_adjoint]
  congr 1
  funext b
  cases b <;> rfl

theorem balanced_conjugation (c : ℚ) (U V : Matrix J J ℂ)
    (N : Matrix (Bool × J) (Bool × J) ℂ) :
    balanceMatrix c Prod.fst*(basis U V*N*(basis U V)ᴴ)*inverseBalanceMatrix c Prod.fst=
      basis U V*(balanceMatrix c Prod.fst*N*inverseBalanceMatrix c Prod.fst)*(basis U V)ᴴ := by
  have ht := (balance_commute c U V).1
  have hs : inverseBalanceMatrix c Prod.fst*(basis U V)ᴴ=
      (basis U V)ᴴ*inverseBalanceMatrix c Prod.fst := by
    rw [basis_adjoint]
    exact (balance_commute c Uᴴ Vᴴ).2
  calc
    _ = (balanceMatrix c Prod.fst*basis U V)*N*((basis U V)ᴴ*inverseBalanceMatrix c Prod.fst) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [ht,← hs]; simp only [Matrix.mul_assoc]

omit [DecidableEq J] in
theorem paired_conjugation (L D : Matrix (Bool × J) (Bool × J) ℂ) :
    paired (L*D*Lᴴ)=parallelOracle (J := Bool) L*paired D*(parallelOracle (J := Bool) L)ᴴ := by
  rw [paired,paired,parallelOracle,parallel_select_adjoint,parallel_select_mul,parallel_select_mul]
  congr 1
  funext b
  cases b <;> simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem gram_commute (U V : Matrix J J ℂ) :
    parallelOracle (J := Bool) (basis U V)*KnownGramPortCandidate.block Prod.fst=
      KnownGramPortCandidate.block Prod.fst*parallelOracle (J := Bool) (basis U V) := by
  ext ⟨b,p,i⟩ ⟨d,q,j⟩
  cases b <;> cases p <;> cases d <;> cases q <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,parallelOracle,basis,select,
      KnownGramPortCandidate.block_apply,good,ite_and,mul_ite,ite_mul]

theorem hamiltonian_conjugation (c : ℚ) (U V B : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (hV : V ∈ Matrix.unitaryGroup J ℂ) :
    hamiltonian c (skewBlock (U*B*Vᴴ))=
      parallelOracle (J := Bool) (basis U V)*hamiltonian c (skewBlock B)*
        (parallelOracle (J := Bool) (basis U V))ᴴ := by
  have hA := parallelOracle_unitary (J := Bool) (basis_unitary U V hU hV)
  have hinv : parallelOracle (J := Bool) (basis U V)*(parallelOracle (J := Bool) (basis U V))ᴴ=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using! Matrix.mem_unitaryGroup_iff.mp hA
  have hg : parallelOracle (J := Bool) (basis U V)*KnownGramPortCandidate.block Prod.fst*
      (parallelOracle (J := Bool) (basis U V))ᴴ=KnownGramPortCandidate.block Prod.fst := by
    rw [gram_commute,Matrix.mul_assoc,hinv,Matrix.mul_one]
  rw [hamiltonian,← skew_conjugation,balanced_conjugation,paired_conjugation,hamiltonian]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hg]

#print axioms gram_commute
#print axioms hamiltonian_conjugation
end Qatlib.CrossHamiltonianTransportCandidate
