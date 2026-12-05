import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalPowerLCU
import QatlibOpenQuestions.Concepts.ResolventCompiler.ComplementSquareRootPolynomial
import QatlibOpenQuestions.Concepts.ResolventCompiler.HermitianPolynomialSqrt
import QatlibOpenQuestions.Concepts.ResolventCompiler.CompletedSignalConstruction
import Qatlib.Concepts.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification
import Mathlib.Tactic.Module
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
Generic source-PR candidate. Matrix CFC is proof-only; unknown spectral data
are not supplied to the circuit. The rational coefficient/PREP word is actual,
but the scale-eight attenuation, where used, is still an exact known real macro.
Finite attenuation replacement and elementary-gate compilation remain separate.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace Qatlib.RationalSqrtTableCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral RationalPrefixCandidate ComplementSquareRootCandidate
open scoped BigOperators
open MatrixSqrtPolynomialCandidate
open scoped BigOperators Matrix.Norms.L2Operator

local instance slotsDecidableEq (m : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Fin m → K) := Fintype.decidablePiFintype

def massQ (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ)/4^n
def coeffQ (n : ℕ) : ℚ := massQ n-massQ (n+1)

theorem massQ_cast (n : ℕ) : (massQ n : ℝ) = mass n := by
  simp [massQ, mass]

theorem coeffQ_cast (n : ℕ) : (coeffQ n : ℝ) = coeff n := by
  simp [coeffQ, coeff, massQ_cast]

theorem coeffQ_nonneg (n : ℕ) : 0 ≤ coeffQ n := by
  have h := coeff_nonneg n
  rw [← coeffQ_cast] at h
  exact_mod_cast h

theorem coeffQ_sum (J : ℕ) : (∑ n : Fin J, coeffQ n.val) = 1-massQ J := by
  have h := coeff_sum J
  rw [← Fin.sum_univ_eq_sum_range coeff J] at h
  have he : ((∑ n : Fin J, coeffQ n.val : ℚ) : ℝ) = 1-(massQ J : ℝ) := by
    simpa only [Rat.cast_sum, coeffQ_cast, massQ_cast] using h
  exact_mod_cast he

def degree (J : ℕ) : Labels (J+3) → ℕ
  | none => 0
  | some j => Fin.cases 1
      (fun t : Fin (J+2) => Fin.addCases (fun n : Fin J => 2*(n.val+1))
        (fun _ : Fin 2 => 0) t) j

def weight (J : ℕ) : Labels (J+3) → ℚ
  | none => 1
  | some j => Fin.cases 1
      (fun t : Fin (J+2) => Fin.addCases (fun n : Fin J => coeffQ n.val)
        (fun _ : Fin 2 => (5+massQ J)/2) t) j

def phase (J : ℕ) : Labels (J+3) → ℂ
  | none => 1
  | some j => Fin.cases Complex.I
      (fun t : Fin (J+2) => Fin.addCases (fun _ : Fin J => -1)
        (fun b : Fin 2 => if b.val=0 then 1 else -1) t) j

theorem table_mass (J : ℕ) : rationalWeightMass (weight J) = 8 := by
  simp only [rationalWeightMass, Fintype.sum_option, weight]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [coeffQ_sum]
  ring

theorem degree_bound (J : ℕ) (hJ : 0 < J) (l : Labels (J+3)) : degree J l ≤ 2*J := by
  cases l with
  | none => simp [degree]
  | some j =>
    refine Fin.cases ?_ (fun t => ?_) j
    · simp [degree]; omega
    · refine Fin.addCases (fun n => ?_) (fun b => ?_) t
      · simp [degree]
      · simp [degree]

theorem weight_nonneg (J : ℕ) (l : Labels (J+3)) : 0 ≤ weight J l := by
  cases l with
  | none => norm_num [weight]
  | some j =>
    refine Fin.cases ?_ (fun t => ?_) j
    · norm_num [weight]
    · refine Fin.addCases (fun n => ?_) (fun b => ?_) t
      · simpa [weight] using coeffQ_nonneg n.val
      · simp only [weight, Fin.cases_succ, Fin.addCases_right]
        unfold massQ
        positivity

theorem phase_valid (J : ℕ) (l : Labels (J+3)) : IsPhase (phase J l) := by
  cases l with
  | none => norm_num [phase, IsPhase]
  | some j =>
    refine Fin.cases ?_ (fun t => ?_) j
    · norm_num [phase, IsPhase]
    · refine Fin.addCases (fun n => ?_) (fun b => ?_) t
      · norm_num [phase, IsPhase]
      · fin_cases b <;> norm_num [phase, IsPhase]

noncomputable def matrixPolyQ (J : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : Matrix I I ℂ :=
  1-∑ n : Fin J, (coeffQ n.val : ℂ) • A^(2*(n.val+1))

theorem matrixPolyQ_eq (J : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : matrixPolyQ J A = matrixPoly J A := by
  simp only [matrixPolyQ, matrixPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← coeffQ_cast, Complex.ofReal_ratCast]

theorem table_target (J : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    (∑ l : Labels (J+3), ((((weight J l/rationalWeightMass (weight J) : ℚ) : ℂ))*phase J l) •
      A^(degree J l)) = (1/8 : ℂ) • (matrixPolyQ J A+Complex.I • A) := by
  rw [table_mass, Fintype.sum_option, Fin.sum_univ_succ]
  simp only [weight, phase, degree, Fin.cases_zero, Fin.cases_succ]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [Fin.sum_univ_two]
  norm_num [matrixPolyQ]
  have hs : (∑ n : Fin J, ((coeffQ n.val : ℂ)/8) • A^(2*(n.val+1))) =
      (1/8 : ℂ) • ∑ n : Fin J, (coeffQ n.val : ℂ) • A^(2*(n.val+1)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_smul]
    congr 1
    ring
  rw [hs]
  module

theorem decode_eight {I : Type} [Fintype I] [DecidableEq I]
    (P C : Matrix I I ℂ) (e : ℝ) (he : ‖C-(1/8 : ℂ) • P‖ ≤ e) :
    ‖P-(8 : ℝ) • C‖ ≤ 8*e := by
  have hid : P-(8 : ℝ) • C = -(8 : ℂ) • (C-(1/8 : ℂ) • P) := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply]
    ring
  rw [hid, norm_smul]
  norm_num
  linarith

/-- The entire public rational table, actual fresh-prefix source word and
matrix CFC tail produce a scale-eight completed-signal block for every J>0. -/
theorem actual_sqrt_polynomial_body (J : ℕ) (hJ : 0 < J) (k : ℕ)
    (K I : Type) [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding A U (encodingFiber seed) (encodingFiber seed))
    (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 5/8) :
    let a : Fin (2*J) := ⟨0, by omega⟩
    let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
    let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
    let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
    let T := positiveComplementSqrt (A*A)+Complex.I • A
    WellFormedAdjointCircuit W ∧
      BlockEncoding T (evaluate O W) R R 8
        ((25/64 : ℝ)^(J+1)+512*((J+3 : ℕ) : ℝ)/2^k) ∧
      T ∈ Matrix.unitaryGroup I ℂ ∧
      adjointQueryCount W = 2*J ∧ adjointGateCount W = 10*J+5 := by
  dsimp only
  let a : Fin (2*J) := ⟨0, by omega⟩
  let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
  let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
  let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
  let P := matrixPolyQ J A+Complex.I • A
  let T := positiveComplementSqrt (A*A)+Complex.I • A
  have h := rational_power_consumer a (degree J) (degree_bound J hJ) (phase J) (phase_valid J)
    (weight J) (weight_nonneg J) (by rw [table_mass]; norm_num) k U henc.unitary seed
  dsimp only at h
  rw [table_target, henc.encoded] at h
  have hR : IsIsometry R := tagFrame_isIsometry _ _ (innerFrame_isometry seed)
  have hraw : ‖compress R (evaluate O W) R-(1/8 : ℂ) • P‖ ≤
      64*((J+3 : ℕ) : ℝ)/2^k := h.2.2.1
  have hdecoded : ‖P-(8 : ℝ) • compress R (evaluate O W) R‖ ≤
      512*((J+3 : ℕ) : ℝ)/2^k :=
    (decode_eight _ _ _ hraw).trans_eq (by ring)
  have hP : BlockEncoding P (evaluate O W) R R 8 (512*((J+3 : ℕ) : ℝ)/2^k) :=
    ⟨h.2.1, hR, hR, by norm_num, by positivity, hdecoded⟩
  have htail : ‖T-P‖ ≤ (25/64 : ℝ)^(J+1) := by
    dsimp only [T,P]
    rw [add_sub_add_right_eq_sub, norm_sub_rev, matrixPolyQ_eq, matrixPoly_eq_aeval]
    exact matrix_polynomial_error J I A hA hAn
  have hT := CompletedSignalCandidate.completed_signal_unitary I A hA (hAn.trans (by norm_num))
  refine ⟨h.1, ?_, hT, h.2.2.2.1, ?_⟩
  · simpa only [add_comm (512*((J+3 : ℕ) : ℝ)/2^k) ((25/64 : ℝ)^(J+1))] using
      hP.perturb (by positivity) htail
  · have hg := h.2.2.2.2.1
    change adjointGateCount W = 2*(J+3)+4*(2*J)-1 at hg
    change adjointGateCount W = 10*J+5
    omega

theorem scale_eight_frame_error {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (O : Matrix H H ℂ) (R : Matrix H I ℂ)
    (cs : List (AdjointStep H)) (T : Matrix I I ℂ) (e : ℝ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (hcs : WellFormedAdjointCircuit cs)
    (hT : T ∈ Matrix.unitaryGroup _ ℂ) (henc : BlockEncoding T (evaluate O cs) R R 8 e) :
    ‖evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (scaleEightAmplifyWord R cs) *
      scaleEightFrame R-scaleEightFrame R*T‖ ≤ Real.sqrt (6750*e) := by
  have hc := scale_eight_three_level_actual_counts H I R cs henc.right_isometry hcs
  have hU := hc.1.evaluate_unitary (tensorGate_unitary (Submonoid.one_mem _) hO)
  have hR := scaleEightFrame_isometry R henc.right_isometry
  have he := scaleEight_compressed_error O R cs T e hO hcs hT henc
  have hb : BlockEncoding T
      (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (scaleEightAmplifyWord R cs))
      (scaleEightFrame R) (scaleEightFrame R) 1 (3375*e) :=
    ⟨hU,hR,hR,by norm_num,mul_nonneg (by norm_num) henc.error_nonneg,by
      simpa only [one_smul, norm_sub_rev] using he⟩
  have h := shared_frame_defect T _ _ _ hT hb
  convert h using 1
  congr 1
  ring

theorem actual_rational_amplified_body (J : ℕ) (hJ : 0 < J) (k : ℕ)
    (K I : Type) [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding A U (encodingFiber seed) (encodingFiber seed))
    (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 5/8) :
    let a : Fin (2*J) := ⟨0, by omega⟩
    let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
    let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
    let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
    let amp : List (AdjointStep (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I))) :=
      scaleEightAmplifyWord R W
    let V : Matrix (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I))
      (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) ℂ :=
      TensorGate (1 : Matrix Bool Bool ℂ) O
    let Z : Matrix (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) I ℂ :=
      scaleEightFrame R
    let T := positiveComplementSqrt (A*A)+Complex.I • A
    let e := (25/64 : ℝ)^(J+1)+512*((J+3 : ℕ) : ℝ)/2^k
    WellFormedAdjointCircuit amp ∧ evaluate V amp ∈
      Matrix.unitaryGroup (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) ℂ ∧
      IsIsometry Z ∧ T ∈ Matrix.unitaryGroup I ℂ ∧
      ‖evaluate V amp*Z-Z*T‖ ≤ Real.sqrt (6750*e) ∧
      ‖evaluate V (adjointCircuit amp)*Z-Z*Tᴴ‖ ≤ Real.sqrt (6750*e) ∧
      adjointQueryCount amp = 54*J ∧ adjointGateCount amp = 270*J+214 ∧
      adjointQueryCount (adjointCircuit amp) = 54*J ∧
      adjointGateCount (adjointCircuit amp) = 270*J+214 := by
  dsimp only
  let a : Fin (2*J) := ⟨0, by omega⟩
  let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
  let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
  let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
  let amp := scaleEightAmplifyWord R W
  let V := TensorGate (1 : Matrix Bool Bool ℂ) O
  let T := positiveComplementSqrt (A*A)+Complex.I • A
  let Z := scaleEightFrame R
  have hb := actual_sqrt_polynomial_body J hJ k K I A U seed henc hA hAn
  dsimp only at hb
  have hO := FreshPrefixCandidate.sourceOracle_unitary (L := Labels (J+3)) a henc.unitary
  have hV : V ∈ Matrix.unitaryGroup _ ℂ := tensorGate_unitary (Submonoid.one_mem _) hO
  have hc := scale_eight_three_level_actual_counts _ I R W hb.2.1.right_isometry hb.1
  have hu := hc.1.evaluate_unitary hV
  have he := scale_eight_frame_error O R W T _ hO hb.1 hb.2.2.1 hb.2.1
  have hi := InitializedAdjointCandidate.adjoint_frame_error (evaluate V amp) T Z
    hu hb.2.2.1 _ he
  rw [← evaluate_adjointCircuit] at hi
  have hq : adjointQueryCount amp = 54*J := by
    rw [hc.2.1, hb.2.2.2.1]
    omega
  have hg : adjointGateCount amp = 270*J+214 := by
    rw [hc.2.2, hb.2.2.2.2]
    omega
  refine ⟨hc.1,hu,scaleEightFrame_isometry R hb.2.1.right_isometry,hb.2.2.1,
    he,hi,hq,hg,?_,?_⟩
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

theorem tag_parallel_all {L H I : Type} [Fintype L] [DecidableEq L]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (l : L) (V : Matrix H H ℂ) (F : Matrix H I ℂ) :
    parallelOracle (J := L) V * tagFrame l F = tagFrame l (V*F) := by
  ext ⟨j,h⟩ i
  by_cases hj : j = l
  · subst j
    simp [parallelOracle, select, tagFrame, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [parallelOracle, select, tagFrame, Matrix.mul_apply, Fintype.sum_prod_type, hj]

theorem tag_frame_all {L H I : Type} [Fintype L] [DecidableEq L]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (l : L) (F : Matrix H I ℂ) (S : Matrix I I ℂ) :
    tagFrame l (F*S) = tagFrame l F*S := by
  rw [tagFrame_eq, tagFrame_eq, Matrix.mul_assoc]

theorem scaleEightFrame_tag {H I : Type} [Fintype H] [Fintype I]
    (R : Matrix H I ℂ) : scaleEightFrame R = tagFrame false R := by
  ext ⟨b,h⟩ i
  cases b <;> simp [scaleEightFrame, tagFrame]

noncomputable def dataFinish (J : ℕ) (K I : Type) [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (S : Matrix I I ℂ) :
    Matrix (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I))
      (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) ℂ :=
  parallelOracle (J := Bool) (parallelOracle (J := Labels (J+3))
    (parallelOracle (J := Bool) (parallelOracle (J := Fin (2*J) → K) S)))

theorem dataFinish_unitary (J : ℕ) (K I : Type) [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    dataFinish J K I S ∈ Matrix.unitaryGroup _ ℂ :=
  parallelOracle_unitary (parallelOracle_unitary (parallelOracle_unitary (parallelOracle_unitary hS)))

theorem dataFinish_frame (J : ℕ) (K I : Type) [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (S : Matrix I I ℂ) (seed : K) :
    let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
    dataFinish J K I S * scaleEightFrame R = scaleEightFrame R*S := by
  dsimp only
  rw [scaleEightFrame_tag, dataFinish, innerFrame, ← tagFrame_one]
  simp only [tag_parallel_all, Matrix.mul_one, ← tag_frame_all]
  rw [Matrix.one_mul]

/-- The complete actual rational-table program includes the final known S gate
and literal inverse. The scale-eight attenuation here is still the exact known
real macro; its finite rational replacement is a separate obligation. -/
theorem actual_finished_rational_body (J : ℕ) (hJ : 0 < J) (k : ℕ)
    (K I : Type) [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding A U (encodingFiber seed) (encodingFiber seed))
    (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 5/8)
    (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    let a : Fin (2*J) := ⟨0, by omega⟩
    let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
    let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
    let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
    let full : List (AdjointStep (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I))) :=
      AdjointStep.gate (dataFinish J K I S) :: scaleEightAmplifyWord R W
    let V : Matrix (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I))
      (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) ℂ :=
      TensorGate (1 : Matrix Bool Bool ℂ) O
    let Z : Matrix (Bool × Total (m := 2*J) (n := J+3) (K := K) (I := I)) I ℂ :=
      scaleEightFrame R
    let T := S*(positiveComplementSqrt (A*A)+Complex.I • A)
    let e := (25/64 : ℝ)^(J+1)+512*((J+3 : ℕ) : ℝ)/2^k
    WellFormedAdjointCircuit full ∧
      ‖evaluate V full*Z-Z*T‖ ≤ Real.sqrt (6750*e) ∧
      ‖evaluate V (adjointCircuit full)*Z-Z*Tᴴ‖ ≤ Real.sqrt (6750*e) ∧
      adjointQueryCount full = 54*J ∧ adjointGateCount full = 270*J+215 ∧
      adjointQueryCount (adjointCircuit full) = 54*J ∧
      adjointGateCount (adjointCircuit full) = 270*J+215 := by
  dsimp only
  let a : Fin (2*J) := ⟨0, by omega⟩
  let W := rationalPowerWord (K := K) (I := I) a (degree J) (phase J) (weight J) k
  let O := FreshPrefixCandidate.sourceOracle (L := Labels (J+3)) a U
  let R := tagFrame (none : Labels (J+3)) (innerFrame (m := 2*J) (I := I) seed)
  let V := TensorGate (1 : Matrix Bool Bool ℂ) O
  let amp := scaleEightAmplifyWord R W
  let Z := scaleEightFrame R
  let T₀ := positiveComplementSqrt (A*A)+Complex.I • A
  let full := AdjointStep.gate (dataFinish J K I S) :: amp
  have h := actual_rational_amplified_body J hJ k K I A U seed henc hA hAn
  dsimp only at h
  have hG := dataFinish_unitary J K I S hS
  have hb : InitializedAdjointCandidate.Bridge Z [.gate (dataFinish J K I S), .forward]
      [.gate S,.forward] :=
    .gate _ _ hG hS (dataFinish_frame J K I S seed) (.forward .nil)
  have he := hb.error (evaluate V amp) T₀ h.2.1 h.2.2.2.1 _ h.2.2.2.2.1
  have herr : ‖evaluate V full*Z-Z*(S*T₀)‖ ≤
      Real.sqrt (6750*((25/64 : ℝ)^(J+1)+512*((J+3 : ℕ) : ℝ)/2^k)) := by
    simpa only [full,evaluate,instructionMatrix,Matrix.mul_one,adjointQueryCount,
      zero_add, Nat.cast_one, one_mul] using he
  have hw : WellFormedAdjointCircuit full :=
    WellFormedAdjointCircuit.gate_cons_iff _ _ |>.mpr ⟨hG,h.1⟩
  have hV : V ∈ Matrix.unitaryGroup _ ℂ := tensorGate_unitary (Submonoid.one_mem _)
    (FreshPrefixCandidate.sourceOracle_unitary a henc.unitary)
  have hi := InitializedAdjointCandidate.adjoint_frame_error (evaluate V full) (S*T₀) Z
    (hw.evaluate_unitary hV) ((Matrix.unitaryGroup I ℂ).mul_mem hS h.2.2.2.1) _ herr
  rw [← evaluate_adjointCircuit] at hi
  have hq : adjointQueryCount full = 54*J := h.2.2.2.2.2.2.1
  have hg : adjointGateCount full = 270*J+215 := by
    change adjointGateCount amp+1 = _
    have hh : adjointGateCount amp = 270*J+214 := h.2.2.2.2.2.2.2.1
    omega
  refine ⟨hw,herr,hi,hq,hg,?_,?_⟩
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

end Qatlib.RationalSqrtTableCandidate
