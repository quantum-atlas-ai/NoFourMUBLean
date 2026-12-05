module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.CPPAdjointRealization
public import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedAdjointBridge
public import Qatlib.Concepts.LocalMachine.LocalTransport.ControlledQueryCircuit
public import Qatlib.Concepts.LcuPostselect.ScaledLCU.ApproximateCoefficientLCU
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositiveComplementSqrtDefs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
CompletedSignalConstruction: generic candidate retained in the OQ source PR for Dev review.
Real phases are chosen independently of the unknown input, but finite phase
production is not certified. Projector, frame and finishing-gate synthesis
remain paid public macro obligations. Controlled source access, when used,
is explicitly supplied; it is not obtained from an uncontrolled black box.
-/
set_option autoImplicit false
namespace Qatlib.CompletedSignalCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped ComplexOrder
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable def labelPrepare : Matrix Bool Bool ℂ :=
  fun b c => realPartAmplitude b * (if b && c then -1 else 1)

theorem labelPrepare_unitary : labelPrepare ∈ Matrix.unitaryGroup Bool ℂ := by
  have hw (b : Bool) : (starRingEnd ℂ) (realPartAmplitude b) * realPartAmplitude b =
      (2 : ℂ)⁻¹ := realPartAmplitude_weight b
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext b c
  cases b <;> cases c <;>
    norm_num [labelPrepare, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, hw]

theorem labelPrepare_column : labelPrepare *ᵥ Ket false = realPartAmplitude := by
  ext b
  cases b <;> simp [labelPrepare, Matrix.mulVec, dotProduct, Ket]

theorem label_prepare_frame {H I : Type} [Fintype H] [DecidableEq H]
    [_finiteI : Fintype I] [_decidableI : DecidableEq I] (F : Matrix H I ℂ) :
    prepareRegister labelPrepare * tagFrame false F = averageFrame F := by
  rw [tagFrame_eq, ← Matrix.mul_assoc, prepareRegister_mul_prepareLift, labelPrepare_column]
  rfl

theorem tag_parallel_compress {H I : Type} [Fintype H] [_decidableH : DecidableEq H]
    [_finiteI : Fintype I] [_decidableI : DecidableEq I] (F : Matrix H I ℂ) (U : Matrix H H ℂ) :
    compress (tagFrame false F) (parallelOracle (J := Bool) U) (tagFrame false F) =
      compress F U F := by
  ext i j
  simp [compress, tagFrame, parallelOracle, select, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]

theorem cpp_frame_eq_tag {H I : Type} (F : Matrix H I ℂ) :
    cppCleanFrame F = tagFrame false F := by
  ext ⟨b, h⟩ i
  cases b <;> simp [cppCleanFrame, tagFrame]

theorem source_frame_eq_average_tag {H I : Type} [Fintype H] [DecidableEq H]
    [_finiteI : Fintype I] [_decidableI : DecidableEq I] (F : Matrix H I ℂ) :
    sourceAverageClean F = averageFrame (tagFrame false F) := by
  ext ⟨j, b, h⟩ i
  cases b <;> simp [sourceAverageClean, averageFrame, prepareLift, cppCleanFrame,
    tagFrame, Matrix.mul_apply, Fintype.sum_prod_type]

theorem average_source_compress {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ) (U : Matrix H H ℂ) :
    compress (sourceAverageClean F) (cppDataOracle (J := Bool) U) (sourceAverageClean F) =
      compress F U F := by
  have hsame (V : Matrix (Bool × H) (Bool × H) ℂ) :
      parallelOracle (J := Bool) V = averageCircuit V V := by
    simp [parallelOracle, averageCircuit]
  rw [source_frame_eq_average_tag]
  unfold cppDataOracle
  rw [← parallelOracle_eq_kronecker, hsame, averageCircuit_compress]
  simp only [tag_parallel_compress]
  module

theorem source_frame_isometry {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ) (hF : IsIsometry F) :
    IsIsometry (sourceAverageClean F) := by
  rw [source_frame_eq_average_tag]
  exact averageFrame_isIsometry (tagFrame_isIsometry false F hF)

theorem i_identity_unitary {H : Type} [Fintype H] [DecidableEq H] :
    Complex.I • (1 : Matrix H H ℂ) ∈ Matrix.unitaryGroup H ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  simp [smul_smul]

noncomputable def imaginaryWord (H : Type) [DecidableEq H] : List (AdjointStep H) :=
  [.gate (Complex.I • (1 : Matrix H H ℂ)), .forward]

noncomputable def halfWord {H : Type} [_finiteH : Fintype H] [DecidableEq H]
    (body : List (AdjointStep H)) : List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) labelPrepare)ᴴ] ++
    compileSelected body (imaginaryWord H) ++ [.gate (prepareRegister (I := H) labelPrepare)]

theorem halfWord_evaluate {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (body : List (AdjointStep H)) :
    evaluate (controlOracle U) (halfWord body) =
      (prepareRegister (I := H) labelPrepare)ᴴ *
        averageCircuit (evaluate U body) (Complex.I • U) * prepareRegister labelPrepare := by
  simp only [halfWord, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one,
    evaluate_compileSelected]
  simp only [imaginaryWord, evaluate, instructionMatrix, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul, averageCircuit]

theorem halfWord_wellFormed {H : Type} [Fintype H] [DecidableEq H]
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (halfWord body) := by
  have hp := prepareRegister_unitary (I := H) labelPrepare_unitary
  have hi : WellFormedAdjointCircuit (imaginaryWord H) := by
    simp only [imaginaryWord, WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.forward_cons_iff, WellFormedAdjointCircuit.nil, and_true]
    exact i_identity_unitary
  have hleft : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)ᴴ] : List (AdjointStep (Bool × H))) := by
    simpa only [WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, and_true]
      using adjoint_unitary hp
  have hright : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)] : List (AdjointStep (Bool × H))) := by
    simpa only [WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, and_true] using hp
  exact (hleft.append (compileSelected_wellFormed hb hi)).append hright

theorem halfWord_counts {H : Type} [Fintype H] [DecidableEq H]
    (body : List (AdjointStep H)) :
    adjointQueryCount (halfWord body) = adjointQueryCount body + 1 ∧
      adjointGateCount (halfWord body) = adjointGateCount body + 5 := by
  simp [halfWord, imaginaryWord, queryCount_compileSelected, gateCount_compileSelected,
    adjointQueryCount, adjointGateCount]

theorem halfWord_compress {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (U : Matrix H H ℂ) (body : List (AdjointStep H))
    (F : Matrix H I ℂ) :
    compress (tagFrame false F) (evaluate (controlOracle U) (halfWord body)) (tagFrame false F) =
      (2 : ℂ)⁻¹ • (compress F (evaluate U body) F + Complex.I • compress F U F) := by
  rw [halfWord_evaluate]
  have he (M : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (tagFrame false F)
          ((prepareRegister (I := H) labelPrepare)ᴴ * M * prepareRegister labelPrepare)
          (tagFrame false F) = compress (averageFrame F) M (averageFrame F) := by
    calc
      _ = compress (prepareRegister labelPrepare * tagFrame false F) M
          (prepareRegister labelPrepare * tagFrame false F) := by
        simp only [compress, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [label_prepare_frame]
  rw [he, averageCircuit_compress, compress_smul]

theorem half_block_encoding {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hbody : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (K A : Matrix I I ℂ) (η : ℝ)
    (hK : BlockEncoding K (evaluate U body) F F 1 η) (hA : compress F U F = A) :
    BlockEncoding (K + Complex.I • A) (evaluate (controlOracle U) (halfWord body))
      (tagFrame false F) (tagFrame false F) 2 η := by
  refine ⟨(halfWord_wellFormed body hbody).evaluate_unitary (controlOracle_unitary hU),
    tagFrame_isIsometry false F hK.left_isometry,
    tagFrame_isIsometry false F hK.right_isometry, by norm_num, hK.error_nonneg, ?_⟩
  rw [halfWord_compress, hA]
  have he : K + Complex.I • A - (2 : ℝ) •
      ((2 : ℂ)⁻¹ • (compress F (evaluate U body) F + Complex.I • A)) =
      K - compress F (evaluate U body) F := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    norm_num
    ring
  rw [he]
  simpa only [one_smul] using hK.error_le

/-- The desired completed signal is unitary for a Hermitian contraction.
The square root is the actual CFC positive complement, not a supplied factor. -/
theorem completed_signal_unitary
    (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1) :
    positiveComplementSqrt (A * A) + Complex.I • A ∈ Matrix.unitaryGroup I ℂ := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hstar : Aᴴ = A := hA
  have hpos : (A * A).PosSemidef := by
    simpa only [hstar] using Matrix.posSemidef_conjTranspose_mul_self A
  have hnorm : ‖A * A‖ ≤ 1 := by
    have hh := Matrix.l2_opNorm_mul A A
    nlinarith [norm_nonneg A]
  have hle : A * A ≤ (1 : Matrix I I ℂ) := by
    simpa only [map_one] using
      (CStarAlgebra.norm_le_iff_le_algebraMap (A * A) zero_le_one hpos.nonneg).mp hnorm
  have hbase : 0 ≤ (1 : Matrix I I ℂ) - A * A := sub_nonneg.mpr hle
  let K := positiveComplementSqrt (A * A)
  have hKpos : 0 ≤ K := CFC.sqrt_nonneg _
  have hKstar : Kᴴ = K := hKpos.posSemidef.isHermitian
  have hKsq : K * K = 1 - A * A := CFC.sqrt_mul_sqrt_self _ hbase
  have hEA : Commute (1 - A * A) A := by
    change (1 - A * A) * A = A * (1 - A * A)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hKA : Commute K A := by
    dsimp [K, positiveComplementSqrt]
    rw [CFC.sqrt_eq_cfc]
    exact hEA.cfc_nnreal NNReal.sqrt
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (K + Complex.I • A)ᴴ * (K + Complex.I • A) = 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hKstar, hstar]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [hI, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, hKA.eq]
  rw [hKsq]
  module

/-- The phase list is fixed by J before the input. Both actual branches use the
same enlarged frame, and the half-LCU is a counted controlled-source word. -/
theorem uniform_half_body (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ),
        ProjectedUnitaryEncoding A U F F → A.IsHermitian → ‖A‖ ≤ 5 / 8 →
        let R := tagFrame false (sourceAverageClean F)
        let V := controlOracle (cppDataOracle (J := Bool) U)
        let body := halfWord (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
        let T := positiveComplementSqrt (A * A) + Complex.I • A
        WellFormedAdjointCircuit body ∧ BlockEncoding T (evaluate V body) R R 2
          ((25 / 64 : ℝ) ^ (J + 1)) ∧
          adjointQueryCount body = 2 * J + 1 ∧ adjointGateCount body = 6 * J + 5 ∧
          T ∈ Matrix.unitaryGroup I ℂ := by
  obtain ⟨Φ, hlen, hbody⟩ := Qatlib.CPPAdjointRealizationCandidate.uniform_sqrt_adjoint_body J hJ
  refine ⟨Φ, hlen, ?_⟩
  intro H I _ _ _ _ A U F henc hHermitian hAn
  dsimp only
  have hs := hbody H I A U F henc hAn
  dsimp only at hs
  have hu := Qatlib.CPPAdjointRealizationCandidate.data_oracle_unitary (L := Bool) U henc.unitary
  have hstar : Aᴴ = A := hHermitian
  have hK := hs.2.1
  rw [hstar] at hK
  have ha : compress (sourceAverageClean F) (cppDataOracle (J := Bool) U)
      (sourceAverageClean F) = A := (average_source_compress F U).trans henc.encoded
  have hc := halfWord_counts (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
  refine ⟨halfWord_wellFormed _ hs.1,
    half_block_encoding _ hu _ hs.1 _ _ _ _ hK ha, ?_, ?_,
    completed_signal_unitary I A hHermitian (hAn.trans (by norm_num))⟩
  · rw [hc.1, hs.2.2.1]
  · rw [hc.2, hs.2.2.2.1]

/-- Full actual coherent amplification of the constructed half-LCU. The
controlled source interface is explicit; no uncontrolled-to-controlled oracle
conversion or finite-phase production is claimed. The frame retains its
declared CPP equal-weight preparation until a separate zero-frame transport. -/
theorem uniform_completed_signal_body (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ),
        ProjectedUnitaryEncoding A U F F → A.IsHermitian → ‖A‖ ≤ 5 / 8 →
        let R := tagFrame false (sourceAverageClean F)
        let V := controlOracle (cppDataOracle (J := Bool) U)
        let half := halfWord (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
        let full := substituteAdjointCircuit half (coherentOAAWord R)
        let T := positiveComplementSqrt (A * A) + Complex.I • A
        WellFormedAdjointCircuit full ∧
          ‖evaluate V full * R - R * T‖ ≤ Real.sqrt (7 * (25 / 64 : ℝ) ^ (J + 1)) ∧
          adjointQueryCount full = 3 * (2 * J + 1) ∧
          adjointGateCount full = 18 * J + 19 ∧
          evaluate V (adjointCircuit full) = (evaluate V full)ᴴ ∧
          adjointQueryCount (adjointCircuit full) = 3 * (2 * J + 1) ∧
          adjointGateCount (adjointCircuit full) = 18 * J + 19 := by
  obtain ⟨Φ, hlen, hhalf⟩ := uniform_half_body J hJ
  refine ⟨Φ, hlen, ?_⟩
  intro H I _ _ _ _ A U F henc hHermitian hAn
  dsimp only
  let R := tagFrame false (sourceAverageClean F)
  let V := controlOracle (cppDataOracle (J := Bool) U)
  let half := halfWord (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
  let T := positiveComplementSqrt (A * A) + Complex.I • A
  let η : ℝ := (25 / 64) ^ (J + 1)
  have hh := hhalf H I A U F henc hHermitian hAn
  change WellFormedAdjointCircuit half ∧ BlockEncoding T (evaluate V half) R R 2 η ∧
    adjointQueryCount half = 2 * J + 1 ∧ adjointGateCount half = 6 * J + 5 ∧
    T ∈ Matrix.unitaryGroup I ℂ at hh
  have he0 : 0 ≤ η := by dsimp [η]; positivity
  have he1 : η ≤ 1 / 4 := by
    have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 25 / 64)
      (by norm_num : (25 / 64 : ℝ) ≤ 1) (show 2 ≤ J + 1 by omega)
    dsimp [η]
    exact hp.trans (by norm_num)
  have hscaled : BlockEncoding T (evaluate V half) R R 2 (4 * (η / 4)) := by
    convert hh.2.1 using 1
    ring
  have hb : InitializedAdjointCandidate.Bridge R [.forward] [.forward] := .forward .nil
  have he := InitializedAdjointCandidate.amplified_bridge_error hb T (evaluate V half)
    (η / 4) hh.2.2.2.2 hscaled (by positivity) (by linarith)
  have hsqrt : 28 * (η / 4) = 7 * η := by ring
  simp only [evaluate, instructionMatrix, Matrix.mul_one, adjointQueryCount,
    Nat.cast_one, zero_add, one_mul, hsqrt] at he
  have hw := coherent_oaa_word_correct (evaluate V half) R hh.2.1.right_isometry hh.2.1.unitary
  have hs := substitute_adjoint_evaluate_cost V half (coherentOAAWord R)
  have hq : adjointQueryCount (substituteAdjointCircuit half (coherentOAAWord R)) =
      3 * (2 * J + 1) := by rw [hs.2.1, hw.2.1, hh.2.2.1]
  have hg : adjointGateCount (substituteAdjointCircuit half (coherentOAAWord R)) =
      18 * J + 19 := by rw [hs.2.2.1, hw.2.1, hw.2.2.1, hh.2.2.2.1]; ring
  refine ⟨hs.2.2.2 hh.1 hw.1, ?_, hq, hg, evaluate_adjointCircuit _ _, ?_, ?_⟩
  · rw [hs.1]
    exact he
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

noncomputable def zeroFrame {H I : Type} (F : Matrix H I ℂ) :
    Matrix (Bool × (Bool × (Bool × H))) I ℂ :=
  tagFrame false (tagFrame false (tagFrame false F))

noncomputable def zeroPrepare (H : Type) [_finiteH : Fintype H] [DecidableEq H] :
    Matrix (Bool × (Bool × (Bool × H))) (Bool × (Bool × (Bool × H))) ℂ :=
  parallelOracle (J := Bool) (prepareRegister (I := Bool × H) labelPrepare)

theorem tag_parallel_action {H I : Type} [Fintype H] [_decidableH : DecidableEq H]
    [_finiteI : Fintype I] [_decidableI : DecidableEq I] (V : Matrix H H ℂ) (F : Matrix H I ℂ) :
    parallelOracle (J := Bool) V * tagFrame false F = tagFrame false (V * F) := by
  ext ⟨b, h⟩ i
  cases b <;> simp [parallelOracle, select, tagFrame, Matrix.mul_apply, Fintype.sum_prod_type]

theorem tag_frame_mul {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [_decidableI : DecidableEq I] (F : Matrix H I ℂ) (S : Matrix I I ℂ) :
    tagFrame false (F * S) = tagFrame false F * S := by
  rw [tagFrame_eq, tagFrame_eq, Matrix.mul_assoc]

theorem zeroPrepare_unitary (H : Type) [Fintype H] [DecidableEq H] :
    zeroPrepare H ∈ Matrix.unitaryGroup (Bool × (Bool × (Bool × H))) ℂ :=
  parallelOracle_unitary (prepareRegister_unitary labelPrepare_unitary)

theorem zeroPrepare_frame {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ) :
    zeroPrepare H * zeroFrame F = tagFrame false (sourceAverageClean F) := by
  unfold zeroPrepare zeroFrame
  rw [tag_parallel_action, label_prepare_frame, source_frame_eq_average_tag]

noncomputable def zeroWord {H : Type} [Fintype H] [DecidableEq H]
    (body : List (AdjointStep (Bool × (Bool × (Bool × H))))) :
    List (AdjointStep (Bool × (Bool × (Bool × H)))) :=
  [.gate (zeroPrepare H)ᴴ] ++ body ++ [.gate (zeroPrepare H)]

theorem zeroWord_evaluate {H : Type} [Fintype H] [DecidableEq H]
    (V : Matrix (Bool × (Bool × (Bool × H))) (Bool × (Bool × (Bool × H))) ℂ)
    (body : List (AdjointStep (Bool × (Bool × (Bool × H))))) :
    evaluate V (zeroWord body) = (zeroPrepare H)ᴴ * evaluate V body * zeroPrepare H := by
  simp [zeroWord, evaluate_append, evaluate, instructionMatrix, Matrix.mul_assoc]

theorem zeroWord_counts {H : Type} [Fintype H] [DecidableEq H]
    (body : List (AdjointStep (Bool × (Bool × (Bool × H))))) :
    adjointQueryCount (zeroWord body) = adjointQueryCount body ∧
      adjointGateCount (zeroWord body) = adjointGateCount body + 2 := by
  simp [zeroWord, adjointQueryCount, adjointGateCount]

theorem zeroWord_wellFormed {H : Type} [Fintype H] [DecidableEq H]
    (body : List (AdjointStep (Bool × (Bool × (Bool × H)))))
    (hbody : WellFormedAdjointCircuit body) : WellFormedAdjointCircuit (zeroWord body) := by
  have hp : WellFormedAdjointCircuit [.gate (zeroPrepare H)] := by
    simpa using zeroPrepare_unitary H
  have ha : WellFormedAdjointCircuit [.gate (zeroPrepare H)ᴴ] := by
    simpa using adjoint_unitary (zeroPrepare_unitary H)
  exact (ha.append hbody).append hp

theorem zeroWord_frame_error {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ)
    (V : Matrix (Bool × (Bool × (Bool × H))) (Bool × (Bool × (Bool × H))) ℂ)
    (body : List (AdjointStep (Bool × (Bool × (Bool × H))))) (T : Matrix I I ℂ)
    (ε : ℝ) (he : ‖evaluate V body * tagFrame false (sourceAverageClean F) -
      tagFrame false (sourceAverageClean F) * T‖ ≤ ε) :
    ‖evaluate V (zeroWord body) * zeroFrame F - zeroFrame F * T‖ ≤ ε := by
  have hp := zeroPrepare_frame F
  have hunit : (zeroPrepare H)ᴴ * zeroPrepare H = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (zeroPrepare_unitary H)
  have ha : (zeroPrepare H)ᴴ * tagFrame false (sourceAverageClean F) = zeroFrame F := by
    rw [← hp, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
  have hid : evaluate V (zeroWord body) * zeroFrame F - zeroFrame F * T =
      (zeroPrepare H)ᴴ * (evaluate V body * tagFrame false (sourceAverageClean F) -
        tagFrame false (sourceAverageClean F) * T) := by
    rw [zeroWord_evaluate, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [hp, ← Matrix.mul_assoc (zeroPrepare H)ᴴ (tagFrame false (sourceAverageClean F)), ha]
  rw [hid]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right
      (l2_norm_unitary_le_one (adjoint_unitary (zeroPrepare_unitary H))) (norm_nonneg _)).trans
      (by simpa only [one_mul] using he))

noncomputable def finishGate {H : Type} [DecidableEq H] (G : Matrix H H ℂ) :
    Matrix (Bool × (Bool × (Bool × H))) (Bool × (Bool × (Bool × H))) ℂ :=
  parallelOracle (J := Bool) (cppDataOracle (J := Bool) G)

theorem finishGate_unitary {H : Type} [Fintype H] [DecidableEq H]
    (G : Matrix H H ℂ) (hG : G ∈ Matrix.unitaryGroup H ℂ) :
    finishGate G ∈ Matrix.unitaryGroup (Bool × (Bool × (Bool × H))) ℂ :=
  parallelOracle_unitary (Qatlib.CPPAdjointRealizationCandidate.data_oracle_unitary G hG)

theorem finishGate_frame {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ) (G : Matrix H H ℂ)
    (S : Matrix I I ℂ) (hGS : G * F = F * S) :
    finishGate G * zeroFrame F = zeroFrame F * S := by
  unfold finishGate cppDataOracle zeroFrame
  rw [← parallelOracle_eq_kronecker, tag_parallel_action, tag_parallel_action, tag_parallel_action, hGS]
  simp only [tag_frame_mul]

/-- One J-dependent phase list constructs a real query program with three new
zero-initialized flags and the actual finishing S gate. The unknown data source
appears only as the explicitly supplied controlled oracle and its adjoint.
Known G and frame/projector production are separate public macro obligations. -/
theorem uniform_finished_zero_body (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A : Matrix I I ℂ) (U G : Matrix H H ℂ) (F : Matrix H I ℂ) (S : Matrix I I ℂ),
        ProjectedUnitaryEncoding A U F F → A.IsHermitian → ‖A‖ ≤ 5 / 8 →
        G ∈ Matrix.unitaryGroup H ℂ → S ∈ Matrix.unitaryGroup I ℂ → G * F = F * S →
        let R := tagFrame false (sourceAverageClean F)
        let V := controlOracle (cppDataOracle (J := Bool) U)
        let half := halfWord (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
        let amp := substituteAdjointCircuit half (coherentOAAWord R)
        let full := AdjointStep.gate (finishGate G) :: zeroWord amp
        let T := S * (positiveComplementSqrt (A * A) + Complex.I • A)
        WellFormedAdjointCircuit full ∧
          ‖evaluate V full * zeroFrame F - zeroFrame F * T‖ ≤
            Real.sqrt (7 * (25 / 64 : ℝ) ^ (J + 1)) ∧
          ‖evaluate V (adjointCircuit full) * zeroFrame F - zeroFrame F * Tᴴ‖ ≤
            Real.sqrt (7 * (25 / 64 : ℝ) ^ (J + 1)) ∧
          adjointQueryCount full = 3 * (2 * J + 1) ∧
          adjointGateCount full = 18 * J + 22 ∧
          adjointQueryCount (adjointCircuit full) = 3 * (2 * J + 1) ∧
          adjointGateCount (adjointCircuit full) = 18 * J + 22 := by
  obtain ⟨Φ, hlen, hcomplete⟩ := uniform_completed_signal_body J hJ
  refine ⟨Φ, hlen, ?_⟩
  intro H I _ _ _ _ A U G F S henc hHermitian hAn hG hS hGS
  dsimp only
  let R := tagFrame false (sourceAverageClean F)
  let V := controlOracle (cppDataOracle (J := Bool) U)
  let half := halfWord (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ)
  let amp := substituteAdjointCircuit half (coherentOAAWord R)
  let full := AdjointStep.gate (finishGate G) :: zeroWord amp
  let T := positiveComplementSqrt (A * A) + Complex.I • A
  let ε := Real.sqrt (7 * (25 / 64 : ℝ) ^ (J + 1))
  have hh := hcomplete H I A U F henc hHermitian hAn
  change WellFormedAdjointCircuit amp ∧
      ‖evaluate V amp * R - R * T‖ ≤ ε ∧
      adjointQueryCount amp = 3 * (2 * J + 1) ∧ adjointGateCount amp = 18 * J + 19 ∧
      evaluate V (adjointCircuit amp) = (evaluate V amp)ᴴ ∧
      adjointQueryCount (adjointCircuit amp) = 3 * (2 * J + 1) ∧
      adjointGateCount (adjointCircuit amp) = 18 * J + 19 at hh
  have hV := controlOracle_unitary (Qatlib.CPPAdjointRealizationCandidate.data_oracle_unitary (L := Bool) U henc.unitary)
  have hT : T ∈ Matrix.unitaryGroup I ℂ :=
    completed_signal_unitary I A hHermitian (hAn.trans (by norm_num))
  have hzw := zeroWord_wellFormed amp hh.1
  have hw : WellFormedAdjointCircuit full :=
    WellFormedAdjointCircuit.gate_cons_iff _ _ |>.mpr ⟨finishGate_unitary G hG, hzw⟩
  have hz := zeroWord_frame_error F V amp T ε hh.2.1
  have hb : InitializedAdjointCandidate.Bridge (zeroFrame F)
      [.gate (finishGate G), .forward] [.gate S, .forward] :=
    .gate _ _ (finishGate_unitary G hG) hS (finishGate_frame F G S hGS) (.forward .nil)
  have hf := hb.error (evaluate V (zeroWord amp)) T (hzw.evaluate_unitary hV) hT ε hz
  have he : ‖evaluate V full * zeroFrame F - zeroFrame F * (S * T)‖ ≤ ε := by
    simpa only [full, evaluate, instructionMatrix, Matrix.mul_one, adjointQueryCount,
      Nat.cast_one, zero_add, one_mul] using hf
  have ha := InitializedAdjointCandidate.adjoint_frame_error
    (evaluate V full) (S * T) (zeroFrame F) (hw.evaluate_unitary hV)
    ((Matrix.unitaryGroup I ℂ).mul_mem hS hT) ε he
  rw [← evaluate_adjointCircuit] at ha
  have hq : adjointQueryCount full = 3 * (2 * J + 1) := by
    simpa only [full, adjointQueryCount, (zeroWord_counts amp).1] using hh.2.2.1
  have hg : adjointGateCount full = 18 * J + 22 := by
    simp only [full, adjointGateCount, (zeroWord_counts amp).2, hh.2.2.2.1]
  refine ⟨hw, he, ha, hq, hg, ?_, ?_⟩
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

end Qatlib.CompletedSignalCandidate
