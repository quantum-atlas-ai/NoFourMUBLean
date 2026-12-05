import QatlibOpenQuestions.Concepts.ResolventCompiler.BalancedGridCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteGridInverse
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
/-! OQ source-PR candidate. Identify the explicit finite ideal inverse
certificate with the exact Reg s preconditioner used by the actual
consumer. The public MSB reindexing retains the phase sign and zero fiber. -/
set_option autoImplicit false
namespace Qatlib.DyadicIdealGridCertificateCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

def equiv (s : ℕ) : Fin (2^s) × I ≃ Reg s × I :=
  Equiv.prodCongr (bitVecEquiv s).symm (Equiv.refl I)

theorem zero_index (s : ℕ) (x : Reg s) : (bitVecEquiv s x).val=0 ↔ x=ZeroStr s := by
  constructor
  · intro h
    have h' : bitVecEquiv s x=0 := Fin.ext h
    have hh := congrArg (bitVecEquiv s).symm h'
    simpa only [Equiv.symm_apply_apply,bitVecEquiv_symm_zero] using! hh
  · intro h
    subst x
    rw [bitVecEquiv_zeroStr]
    rfl

omit [Fintype I] in
theorem fourier_relabel (s : ℕ) : GridPreconditionerPerturbationCandidate.idealFourier (I := I) s=
    relabelGate (equiv (I := I) s) (FourierResolventCertificateCandidate.fourier (2^s)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [GridPreconditionerPerturbationCandidate.idealFourier,FourierResolventCertificateCandidate.fourier,
    prepareRegister,equiv,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply]

omit [Fintype I] in
theorem balance_relabel (s : ℕ) :
    DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)=
      relabelGate (equiv (I := I) s) (BalancedGridCertificateCandidate.balance (2^s)) := by
  have hz (x : Reg s) : bitVecEquiv s x=0 ↔ x=ZeroStr s := by
    constructor
    · intro h
      exact (zero_index s x).mp (congrArg Fin.val h)
    · intro h
      rw [h,bitVecEquiv_zeroStr]
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [DyadicHadamardFactorCandidate.factor,DyadicPreconditionerWordCandidate.gridZero,
    BalancedGridCertificateCandidate.balance,DyadicHadamardFactorCandidate.attenuation_identity,
    equiv,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.diagonal_apply,
    (bitVecEquiv s).injective.eq_iff,hz]

omit [Fintype I] in
theorem grid_relabel (s : ℕ) (M : Matrix I I ℂ) :
    1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.ideal s) M=
      relabelGate (equiv (I := I) s) (FourierResolventCertificateCandidate.grid (2^s) M) := by
  have hz (x : Reg s) : ((starRingEnd ℂ) (primRoot (2^s)))^(bitVecEquiv s x).val=
      FiniteRootPolynomialCandidate.rootPhase (2^s) (bitVecEquiv s x) := by
    rw [← map_pow,← zpow_natCast,primRoot_conj_zpow]
    rfl
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases hxy : x=y
  · subst y
    by_cases hij : i=j <;>
      simp [DyadicGridPhaseCandidate.ideal,hz,
        FourierResolventCertificateCandidate.grid,equiv,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
        select,Matrix.kroneckerMap_apply,Matrix.one_apply,hij]
  · have hb : bitVecEquiv s x ≠ bitVecEquiv s y := fun h => hxy ((bitVecEquiv s).injective h)
    simp [DyadicGridPhaseCandidate.ideal,hxy,
      FourierResolventCertificateCandidate.grid,equiv,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
      select,Matrix.kroneckerMap_apply,Matrix.one_apply,hb]

theorem matrix_relabel (s : ℕ) (M : Matrix I I ℂ) :
    FiniteGridInverseCandidate.idealMatrix s M=
      relabelGate (equiv (I := I) s) (BalancedGridCertificateCandidate.matrix (2^s) M) := by
  have ha (A : Matrix (Fin (2^s) × I) (Fin (2^s) × I) ℂ) :
      relabelGate (equiv (I := I) s) Aᴴ=(relabelGate (equiv (I := I) s) A)ᴴ :=
    (relabelWiring (equiv (I := I) s)).adjoint A
  simp only [FiniteGridInverseCandidate.idealMatrix,BalancedGridCertificateCandidate.matrix,
    FourierResolventCertificateCandidate.unbalanced,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,ha,
    ← balance_relabel,← fourier_relabel,← grid_relabel]

noncomputable def inverse (s : ℕ) (M B : Matrix I I ℂ) : Matrix (Reg s × I) (Reg s × I) ℂ :=
  relabelGate (equiv (I := I) s) (BalancedGridCertificateCandidate.inverse (2^s) M B)

theorem inverse_pair (s : ℕ) (M B : Matrix I I ℂ) (hB : (1-M^(2^s))*B=1) :
    FiniteGridInverseCandidate.idealMatrix s M*inverse s M B=1 ∧
      inverse s M B*FiniteGridInverseCandidate.idealMatrix s M=1 := by
  have h := BalancedGridCertificateCandidate.inverse_pair (2^s) (pow_pos (by decide) _) M B hB
  constructor
  · rw [matrix_relabel,inverse,← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,h.1,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  · rw [matrix_relabel,inverse,← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,h.2,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]

theorem inverse_zero_corner (s : ℕ) (M B : Matrix I I ℂ) :
    compress (encodingFiber (ZeroStr s)) (inverse s M B) (encodingFiber (ZeroStr s))=(2 : ℝ)^s • B := by
  have h := BalancedGridCertificateCandidate.inverse_zero_corner (2^s) (pow_pos (by decide) _) M B
  ext i j
  have he := congrFun (congrFun h i) j
  simpa [inverse,equiv,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,compress_encodingFiber_eq,
    bitVecEquiv_zeroStr] using he

#print axioms matrix_relabel
#print axioms inverse_pair
#print axioms inverse_zero_corner
end Qatlib.DyadicIdealGridCertificateCandidate
