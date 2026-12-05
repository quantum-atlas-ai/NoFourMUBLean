import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedLCUMatrix
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MergedRationalBodyCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral MergedLCUTableCandidate MergedLCUMatrixCandidate
open FiniteInverseCorrectionCandidate MatrixSqrtPolynomialCandidate
open RationalPrefixCandidate RationalSqrtTableCandidate
open scoped Matrix.Norms.L2Operator

local instance slotsDecidableEq (m : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Fin m → K) := Fintype.decidablePiFintype

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Public data are shared before forming the actual finite PREPARE/prefix word. -/
noncomputable def mergedWord (γ : ℚ) (J L : ℕ) (a : Fin (degreeBound J L)) (k : ℕ) :
    List (AdjointStep (Total (m := degreeBound J L) (n := degreeBound J L+2) (K := K) (I := I))) :=
  let data := tableData γ J L
  rationalPowerWord a (powerDegree (degreeBound J L)) (MergedLCUTableCandidate.phase (degreeBound J L))
    (MergedLCUTableCandidate.weight data) k

/-- The actual merged finite word encodes the completed signal of the corrected
generator. It uses one LCU; no intermediate correction oracle is supplied. -/
theorem actual_merged_body (γ : ℚ) (hγ : 1 ≤ γ) (J L : ℕ) (hL : 0 < L) (k : ℕ)
    (B : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding B U (encodingFiber seed) (encodingFiber seed))
    (hB : B.IsHermitian) (hZn : ‖correctionMatrix γ J B‖ ≤ 5/8) :
    let a : Fin (degreeBound J L) := ⟨0,by dsimp [degreeBound]; positivity⟩
    let W := mergedWord (K := K) (I := I) γ J L a k
    let O := FreshPrefixCandidate.sourceOracle (L := Labels (degreeBound J L+2)) a U
    let R := tagFrame (none : Labels (degreeBound J L+2))
      (innerFrame (m := degreeBound J L) (I := I) seed)
    let Z := correctionMatrix γ J B
    let T := positiveComplementSqrt (Z*Z)+Complex.I • Z
    WellFormedAdjointCircuit W ∧
      BlockEncoding T (evaluate O W) R R 8
        ((25/64 : ℝ)^(L+1)+512*((degreeBound J L+2 : ℕ) : ℝ)/2^k) ∧
      T ∈ Matrix.unitaryGroup I ℂ ∧
      adjointQueryCount W=degreeBound J L ∧
      adjointGateCount W=6*degreeBound J L+3 := by
  try dsimp only
  let a : Fin (degreeBound J L) := ⟨0,by dsimp [degreeBound]; positivity⟩
  let W := mergedWord (K := K) (I := I) γ J L a k
  let O := FreshPrefixCandidate.sourceOracle (L := Labels (degreeBound J L+2)) a U
  let R := tagFrame (none : Labels (degreeBound J L+2))
    (innerFrame (m := degreeBound J L) (I := I) seed)
  let Z := correctionMatrix γ J B
  let P := matrixPolyQ L Z+Complex.I • Z
  let T := positiveComplementSqrt (Z*Z)+Complex.I • Z
  have hZ : Z.IsHermitian := correctionMatrix_hermitian γ J B hB
  have h := rational_power_consumer a (powerDegree (degreeBound J L)) (powerDegree_bound _)
    (MergedLCUTableCandidate.phase (degreeBound J L)) (phase_isPhase _)
    (MergedLCUTableCandidate.weight (tableData γ J L))
    (table_weight_nonneg γ hγ J L hL) (by rw [MergedLCUTableCandidate.table_mass]; norm_num)
    k U henc.unitary seed
  try dsimp only at h
  rw [normalized_table_target γ J L hL,henc.encoded] at h
  have hR : IsIsometry R := tagFrame_isIsometry _ _ (innerFrame_isometry seed)
  have hraw : ‖compress R (evaluate O W) R-(1/8 : ℂ) • P‖ ≤
      64*((degreeBound J L+2 : ℕ) : ℝ)/2^k := h.2.2.1
  have hdecoded : ‖P-(8 : ℝ) • compress R (evaluate O W) R‖ ≤
      512*((degreeBound J L+2 : ℕ) : ℝ)/2^k :=
    (decode_eight _ _ _ hraw).trans_eq (by ring)
  have hP : BlockEncoding P (evaluate O W) R R 8
      (512*((degreeBound J L+2 : ℕ) : ℝ)/2^k) :=
    ⟨h.2.1,hR,hR,by norm_num,by positivity,hdecoded⟩
  have htail : ‖T-P‖ ≤ (25/64 : ℝ)^(L+1) := by
    dsimp only [T,P]
    rw [add_sub_add_right_eq_sub,norm_sub_rev,matrixPolyQ_eq,matrixPoly_eq_aeval]
    exact matrix_polynomial_error L I Z hZ hZn
  have hT := CompletedSignalCandidate.completed_signal_unitary I Z hZ (hZn.trans (by norm_num))
  refine ⟨h.1,?_,hT,h.2.2.2.1,?_⟩
  · simpa only [add_comm (512*((degreeBound J L+2 : ℕ) : ℝ)/2^k) ((25/64 : ℝ)^(L+1))] using
      hP.perturb (by positivity) htail
  · have hg := h.2.2.2.2.1
    change adjointGateCount W=2*(degreeBound J L+2)+4*degreeBound J L-1 at hg
    change adjointGateCount W=6*degreeBound J L+3
    omega

#print axioms actual_merged_body
end Qatlib.MergedRationalBodyCandidate
