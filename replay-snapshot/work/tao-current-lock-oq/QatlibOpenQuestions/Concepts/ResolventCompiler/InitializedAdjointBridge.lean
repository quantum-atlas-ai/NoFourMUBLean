module

public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
public import Qatlib.Concepts.SharedAncilla.AncillaProduct.SharedAncillaUnitaryProduct
public import Qatlib.Concepts.CoherentSim.CoherentOAA.RobustCoherentImplementation

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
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
Candidate generic interface, retained in the OQ source PR for Dev review.
It extends the forward-only CleanCircuitBridge to actual adjoint words.
No theorem here constructs the port converter or its elementary gates.
Gatewise unitarity does not certify oracle independence or efficient production
of the explicit matrices or the frame. Counts below are syntactic macro counts;
their implementation costs must be discharged by the actual producer.
-/
set_option autoImplicit false

namespace Qatlib.InitializedAdjointCandidate

open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

/-- Actual and ideal words retain distinct dirty-space extensions of known gates. -/
inductive Bridge (F : Matrix H I ℂ) :
    List (AdjointStep H) → List (AdjointStep I) → Prop
  | nil : Bridge F [] []
  | gate {cs ds} (U : Matrix H H ℂ) (V : Matrix I I ℂ)
      (hU : U ∈ Matrix.unitaryGroup H ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
      (hF : U * F = F * V) (tail : Bridge F cs ds) :
      Bridge F (.gate U :: cs) (.gate V :: ds)
  | forward {cs ds} (tail : Bridge F cs ds) :
      Bridge F (.forward :: cs) (.forward :: ds)
  | backward {cs ds} (tail : Bridge F cs ds) :
      Bridge F (.backward :: cs) (.backward :: ds)

theorem Bridge.wellFormed {F : Matrix H I ℂ} {cs ds} (h : Bridge F cs ds) :
    WellFormedAdjointCircuit cs ∧ WellFormedAdjointCircuit ds := by
  induction h with
  | nil => simp
  | gate U V hU hV _ _ ih => simp [hU, hV, ih.1, ih.2]
  | forward _ ih => simpa using ih
  | backward _ ih => simpa using ih

theorem Bridge.counts {F : Matrix H I ℂ} {cs ds} (h : Bridge F cs ds) :
    adjointQueryCount cs = adjointQueryCount ds ∧
      adjointGateCount cs = adjointGateCount ds := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | gate _ _ _ _ _ _ ih => simp [adjointQueryCount, adjointGateCount, ih]
  | forward _ ih => simp [adjointQueryCount, adjointGateCount, ih]
  | backward _ ih => simp [adjointQueryCount, adjointGateCount, ih]

/-- Inverting the same actual unitary preserves the initialized-frame error. -/
theorem adjoint_frame_error (W : Matrix H H ℂ) (A : Matrix I I ℂ)
    (F : Matrix H I ℂ) (hW : W ∈ Matrix.unitaryGroup H ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (ε : ℝ) (he : ‖W * F - F * A‖ ≤ ε) :
    ‖Wᴴ * F - F * Aᴴ‖ ≤ ε := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have hid : Wᴴ * (F * A - W * F) * Aᴴ = Wᴴ * F - F * Aᴴ := by
    calc
      _ = Wᴴ * F * (A * Aᴴ) - (Wᴴ * W) * F * Aᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [hWW, hAA]; simp
  rw [← hid]
  have hnW : ‖Wᴴ‖ ≤ 1 := l2_norm_unitary_le_one (adjoint_unitary hW)
  have hnA : ‖Aᴴ‖ ≤ 1 := l2_norm_unitary_le_one (adjoint_unitary hA)
  have hn : ‖F * A - W * F‖ ≤ ε := by rwa [norm_sub_rev]
  calc
    _ ≤ (‖Wᴴ‖ * ‖F * A - W * F‖) * ‖Aᴴ‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖F * A - W * F‖) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hnW (norm_nonneg _)) hnA (norm_nonneg _)
      (by positivity)
    _ ≤ ε := by simpa using hn

private theorem frame_product_error (U : Matrix H H ℂ) (V : Matrix H H ℂ)
    (A B : Matrix I I ℂ) (F : Matrix H I ℂ) (ε η : ℝ)
    (hU : ‖U‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (he : ‖U * F - F * A‖ ≤ ε) (hh : ‖V * F - F * B‖ ≤ η) :
    ‖(U * V) * F - F * (A * B)‖ ≤ η + ε := by
  have hid : (U * V) * F - F * (A * B) =
      U * (V * F - F * B) + (U * F - F * A) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hid]
  calc
    _ ≤ ‖U * (V * F - F * B)‖ + ‖(U * F - F * A) * B‖ := norm_add_le _ _
    _ ≤ ‖V * F - F * B‖ + ‖U * F - F * A‖ := by
      apply add_le_add
      · exact (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans_eq (one_mul _))
      · exact (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq (mul_one _))
    _ ≤ η + ε := add_le_add hh he

/-- Every forward or backward source call pays once. Known gates pay no source
error; physical leakage is propagated by actual unitaries, never reset. -/
theorem Bridge.error {F : Matrix H I ℂ} {cs ds} (h : Bridge F cs ds)
    (W : Matrix H H ℂ) (A : Matrix I I ℂ)
    (hW : W ∈ Matrix.unitaryGroup H ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (ε : ℝ) (he : ‖W * F - F * A‖ ≤ ε) :
    ‖evaluate W cs * F - F * evaluate A ds‖ ≤ (adjointQueryCount ds : ℝ) * ε := by
  induction h with
  | nil => simp [evaluate, adjointQueryCount]
  | @gate cs ds U V hU hV hF tail ih =>
    have hb := l2_norm_unitary_le_one (tail.wellFormed.2.evaluate_unitary hA)
    have hz : ‖U * F - F * V‖ ≤ 0 := by rw [hF, sub_self, norm_zero]
    have hh := frame_product_error U (evaluate W cs) V (evaluate A ds) F
      0 ((adjointQueryCount ds : ℝ) * ε) (l2_norm_unitary_le_one hU) hb hz ih
    simpa [evaluate, instructionMatrix, adjointQueryCount] using hh
  | @forward cs ds tail ih =>
    have hb := l2_norm_unitary_le_one (tail.wellFormed.2.evaluate_unitary hA)
    have hh := frame_product_error W (evaluate W cs) A (evaluate A ds) F
      ε ((adjointQueryCount ds : ℝ) * ε) (l2_norm_unitary_le_one hW) hb he ih
    simpa [evaluate, instructionMatrix, adjointQueryCount, add_mul] using hh
  | @backward cs ds tail ih =>
    have hb := l2_norm_unitary_le_one (tail.wellFormed.2.evaluate_unitary hA)
    have hh := frame_product_error Wᴴ (evaluate W cs) Aᴴ (evaluate A ds) F
      ε ((adjointQueryCount ds : ℝ) * ε)
      (l2_norm_unitary_le_one (adjoint_unitary hW)) hb
      (adjoint_frame_error W A F hW hA ε he) ih
    simpa [evaluate, instructionMatrix, adjointQueryCount, add_mul] using hh

theorem Bridge.append {F : Matrix H I ℂ} {cs ds cs' ds'}
    (h : Bridge F cs ds) (h' : Bridge F cs' ds') :
    Bridge F (cs ++ cs') (ds ++ ds') := by
  induction h with
  | nil => exact h'
  | gate U V hU hV hF _ ih => exact .gate U V hU hV hF ih
  | forward _ ih => exact .forward ih
  | backward _ ih => exact .backward ih

/-- Literal reversal, with both query directions paid, is another valid bridge. -/
theorem Bridge.adjoint {F : Matrix H I ℂ} {cs ds} (h : Bridge F cs ds) :
    Bridge F (adjointCircuit cs) (adjointCircuit ds) := by
  induction h with
  | nil => exact .nil
  | gate U V hU hV hF _ ih =>
    have hz : ‖U * F - F * V‖ ≤ 0 := by rw [hF, sub_self, norm_zero]
    have ha : Uᴴ * F = F * Vᴴ := sub_eq_zero.mp
      (norm_le_zero_iff.mp (adjoint_frame_error U V F hU hV 0 hz))
    exact ih.append (.gate Uᴴ Vᴴ (adjoint_unitary hU) (adjoint_unitary hV) ha .nil)
  | forward _ ih => exact ih.append (.backward .nil)
  | backward _ ih => exact ih.append (.forward .nil)

/-- Apply the frozen cubic amplifier to the actual half-scale block, then use
its whole initialized-workspace action in an arbitrary bridged adjoint word.
The factor 4δ is the decoded scale-two error, not the raw corner error 2δ. -/
theorem amplified_bridge_error {F : Matrix H I ℂ} {cs ds} (hb : Bridge F cs ds)
    (T : Matrix I I ℂ) (U : Matrix H H ℂ) (δ : ℝ)
    (hT : T ∈ Matrix.unitaryGroup I ℂ) (h : BlockEncoding T U F F 2 (4 * δ))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 16) :
    ‖evaluate (coherentOAAOperator U F) cs * F - F * evaluate T ds‖ ≤
      (adjointQueryCount ds : ℝ) * Real.sqrt (28 * δ) := by
  have hδ2 : δ ^ 2 ≤ δ / 16 := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ / 256 := by
    have hmul := mul_le_mul_of_nonneg_left hδ2 hδ
    nlinarith
  have hbound : coherentOAAError (4 * δ) ≤ 14 * δ := by
    unfold coherentOAAError
    nlinarith
  have hw := coherent_oaa_word_correct U F h.right_isometry h.unitary
  have hc := coherent_oaa_compressed_error T U F (4 * δ) hT h
  have he : BlockEncoding T (coherentOAAOperator U F) F F 1 (14 * δ) := by
    refine ⟨hw.2.2.2.1, h.left_isometry, h.right_isometry, by norm_num,
      by positivity, ?_⟩
    simpa only [one_smul, norm_sub_rev] using hc.2.trans hbound
  have hframe := shared_frame_defect T (coherentOAAOperator U F) F (14 * δ) hT he
  have hframe' : ‖coherentOAAOperator U F * F - F * T‖ ≤ Real.sqrt (28 * δ) := by
    convert hframe using 1
    congr 1
    ring
  exact hb.error (coherentOAAOperator U F) T hw.2.2.2.1 hT _ hframe'

/-- The private-zero reflection fixes the initialized frame while retaining its
actual minus sign on dirty private work. It is not replaced by full identity. -/
theorem private_reflection_frame (F : Matrix H I ℂ) (hF : IsIsometry F) :
    ReflectionAbout (rangeProjector F) * F = F * (1 : Matrix I I ℂ) := by
  rw [ReflectionAbout, Matrix.sub_mul, Matrix.smul_mul, rangeProjector_mul hF]
  simp only [Matrix.one_mul, Matrix.mul_one]
  module

/-- Concrete repeated-scratch use: three source directions, two real private
reflections, and no intermediate projection, reset or measurement. -/
theorem private_reflection_consumer (F : Matrix H I ℂ) (hF : IsIsometry F)
    (W : Matrix H H ℂ) (A : Matrix I I ℂ)
    (hW : W ∈ Matrix.unitaryGroup H ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (ε : ℝ) (he : ‖W * F - F * A‖ ≤ ε) :
    let R := ReflectionAbout (rangeProjector F)
    let cs : List (AdjointStep H) := [.forward, .gate R, .backward, .gate R, .forward]
    ‖evaluate W cs * F - F * A‖ ≤ 3 * ε ∧
      adjointQueryCount cs = 3 ∧ adjointGateCount cs = 2 := by
  dsimp only
  let R := ReflectionAbout (rangeProjector F)
  let cs : List (AdjointStep H) := [.forward, .gate R, .backward, .gate R, .forward]
  let ds : List (AdjointStep I) := [.forward, .gate 1, .backward, .gate 1, .forward]
  have hR : R ∈ Matrix.unitaryGroup H ℂ :=
    reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hF)
  have hb : Bridge F cs ds := .forward (.gate R 1 hR (Submonoid.one_mem _)
    (private_reflection_frame F hF) (.backward (.gate R 1 hR (Submonoid.one_mem _)
      (private_reflection_frame F hF) (.forward .nil))))
  have hh := hb.error W A hW hA ε he
  have hAA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hid : evaluate A ds = A := by
    simp [ds, evaluate, instructionMatrix, hAA]
  rw [hid] at hh
  refine ⟨?_, rfl, rfl⟩
  simpa [cs, ds, adjointQueryCount] using hh

/-- Raw corner error is multiplied by the decoding scale before amplification. -/
theorem half_scale_encoding (F : Matrix H I ℂ) (hF : IsIsometry F)
    (T : Matrix I I ℂ) (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ‖compress F U F - (1 / 2 : ℝ) • T‖ ≤ 2 * δ) :
    BlockEncoding T U F F 2 (4 * δ) := by
  refine ⟨hU, hF, hF, by norm_num, by positivity, ?_⟩
  have hid : T - (2 : ℝ) • compress F U F =
      (-2 : ℝ) • (compress F U F - (1 / 2 : ℝ) • T) := by module
  rw [hid, norm_smul]
  norm_num
  linarith

/-- The actual LCU body is expanded into cubic amplification and then into the
actual downstream word. All inverse calls expand the literal body adjoint.
Only the body corner premise remains external; no QSVT phase producer is assumed
to have been formalized by this consumer. Fixed macros still need gate synthesis. -/
theorem expanded_amplifier_consumer {F : Matrix H I ℂ} {cs ds}
    (hb : Bridge F cs ds) (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hbody : WellFormedAdjointCircuit body)
    (T : Matrix I I ℂ) (hT : T ∈ Matrix.unitaryGroup I ℂ) (hF : IsIsometry F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 16)
    (hc : ‖compress F (evaluate O body) F - (1 / 2 : ℝ) • T‖ ≤ 2 * δ) :
    let amp := substituteAdjointCircuit body (coherentOAAWord F)
    let full := substituteAdjointCircuit amp cs
    WellFormedAdjointCircuit full ∧
      ‖evaluate O full * F - F * evaluate T ds‖ ≤
        (adjointQueryCount ds : ℝ) * Real.sqrt (28 * δ) ∧
      adjointQueryCount full = 3 * adjointQueryCount ds * adjointQueryCount body ∧
      adjointGateCount full = adjointGateCount ds +
        adjointQueryCount ds * (4 + 3 * adjointGateCount body) ∧
      adjointQueryCount (adjointCircuit full) = adjointQueryCount full := by
  dsimp only
  have hu := hbody.evaluate_unitary hO
  have hw := coherent_oaa_word_correct (evaluate O body) F hF hu
  have hi := substitute_adjoint_evaluate_cost O body (coherentOAAWord F)
  have ho := substitute_adjoint_evaluate_cost O
    (substituteAdjointCircuit body (coherentOAAWord F)) cs
  have he := amplified_bridge_error hb T (evaluate O body) δ hT
    (half_scale_encoding F hF T (evaluate O body) hu δ hδ hc) hδ hsmall
  refine ⟨ho.2.2.2 (hi.2.2.2 hbody hw.1) hb.wellFormed.1, ?_, ?_, ?_, by simp⟩
  · rw [ho.1, hi.1]
    exact he
  · rw [ho.2.1, hi.2.1, hw.2.1, hb.counts.1]
    ring
  · rw [ho.2.2.1, hi.2.2.1, hw.2.1, hw.2.2.1, hb.counts.1, hb.counts.2]

/-- The final known port gate is part of the actual body. For the Julia-port
application it supplies S in U_alpha = S T, and costs one additional macro. -/
theorem expanded_finished_port_consumer {F : Matrix H I ℂ} {cs ds}
    (hb : Bridge F cs ds) (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hbody : WellFormedAdjointCircuit body)
    (T S : Matrix I I ℂ) (G : Matrix H H ℂ)
    (hT : T ∈ Matrix.unitaryGroup I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ)
    (hG : G ∈ Matrix.unitaryGroup H ℂ) (hGS : G * F = F * S)
    (hF : IsIsometry F) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 16)
    (hc : ‖compress F (evaluate O body) F - (1 / 2 : ℝ) • T‖ ≤ 2 * δ) :
    let conv := AdjointStep.gate G :: substituteAdjointCircuit body (coherentOAAWord F)
    let full := substituteAdjointCircuit conv cs
    WellFormedAdjointCircuit full ∧
      ‖evaluate O full * F - F * evaluate (S * T) ds‖ ≤
        (adjointQueryCount ds : ℝ) * Real.sqrt (28 * δ) ∧
      adjointQueryCount full = 3 * adjointQueryCount ds * adjointQueryCount body ∧
      adjointGateCount full = adjointGateCount ds +
        adjointQueryCount ds * (5 + 3 * adjointGateCount body) ∧
      adjointQueryCount (adjointCircuit full) = adjointQueryCount full := by
  dsimp only
  have hu := hbody.evaluate_unitary hO
  have hw := coherent_oaa_word_correct (evaluate O body) F hF hu
  have hi := substitute_adjoint_evaluate_cost O body (coherentOAAWord F)
  have hg : Bridge F [.gate G, .forward] [.gate S, .forward] :=
    .gate G S hG hS hGS (.forward .nil)
  have he := amplified_bridge_error hg T (evaluate O body) δ hT
    (half_scale_encoding F hF T (evaluate O body) hu δ hδ hc) hδ hsmall
  let conv := AdjointStep.gate G :: substituteAdjointCircuit body (coherentOAAWord F)
  have hconv : WellFormedAdjointCircuit conv :=
    WellFormedAdjointCircuit.gate_cons_iff G _ |>.mpr ⟨hG, hi.2.2.2 hbody hw.1⟩
  have hframe : ‖evaluate O conv * F - F * (S * T)‖ ≤ Real.sqrt (28 * δ) := by
    simpa [conv, evaluate, instructionMatrix, hi.1, coherentOAAOperator,
      adjointQueryCount] using he
  have ho := substitute_adjoint_evaluate_cost O conv cs
  have hh := hb.error (evaluate O conv) (S * T) (hconv.evaluate_unitary hO)
    ((Matrix.unitaryGroup I ℂ).mul_mem hS hT) _ hframe
  refine ⟨ho.2.2.2 hconv hb.wellFormed.1, ?_, ?_, ?_, by simp⟩
  · rw [ho.1]
    exact hh
  · change adjointQueryCount (substituteAdjointCircuit conv cs) = _
    rw [ho.2.1]
    simp only [conv, adjointQueryCount, hi.2.1, hw.2.1, hb.counts.1]
    ring
  · change adjointGateCount (substituteAdjointCircuit conv cs) = _
    rw [ho.2.2.1]
    simp only [conv, adjointGateCount, hi.2.2.1, hw.2.1, hw.2.2.1,
      hb.counts.1, hb.counts.2]
    ring

end Qatlib.InitializedAdjointCandidate
