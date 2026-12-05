import MUB6Joint.SideSigns.Cap2346Native
import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.PilotBox.Cap2346SmallGraph
import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer
import MUB6Joint.PilotBox.Cap2346WeightedOnBall
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.SideSigns.Cap2346Sides

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Metric
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual
open MUB6Joint.PilotBox.Cap2346Subdiv
open GramContinuation (Phase gram phaseMatrix6)
open PhysicalNormalMap (Parameters)
open MatchedChart (chart)
open MatchedPhaseError (flatten tangent)
open NormalBasis (horizontal normalCombination)
open Cap2346Output (normal_output normal_read)
open CornerOutputMatrix (action)

private theorem native_hadamard (Q : Phase) (physical : gram Q = (6 : ℂ) • 1) :
    Hadamard6.IsHadamard (phaseMat (nativePhase Q)) := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  constructor
  · intro i j
    simp [phaseMat, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  · change (phaseMatrix6 Q).submatrix e e * ((phaseMatrix6 Q).submatrix e e)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    change (gram Q).submatrix e e = _
    rw [physical]
    change (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

private theorem from_phase_budget (Q : Phase) (w : Fin 4 → ℝ)
    (budget : ‖flatten Q - flatten (NormalGram.lift Group00.seed2346.phases) -
      flatten (tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w))‖ <
      (Group00.seed2346.normal : ℝ)) : InTube Q w := by
  intro i j
  let E := Q - NormalGram.lift Group00.seed2346.phases -
    tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w)
  have inside : ‖flatten E‖ < (Group00.seed2346.normal : ℝ) := by
    simpa only [E, map_sub] using budget
  have pointwise : |E i j| ≤ (Group00.seed2346.normal : ℝ) :=
    (PiLp.norm_apply_le (flatten E) (i,j)).trans inside.le
  have read : tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w) i j =
      ∑ k, (((Group00.seed2346.frame.u i j k : ℚ) / Group00.seed2346.frame.den : ℚ) : ℝ) * w k := by
    simp only [tangent, Envelope.directions, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Rat.cast_div, Rat.cast_intCast]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  change |Q i j - (Group00.seed2346.phases i j : ℝ) -
    ∑ k, (((Group00.seed2346.frame.u i j k : ℚ) / Group00.seed2346.frame.den : ℚ) : ℝ) * w k|
      ≤ (Group00.seed2346.normal : ℝ)
  simpa only [E, Matrix.sub_apply, read, NormalGram.lift, Matrix.map_apply, Rat.coe_castHom] using pointwise

open SourceChartCoordinates (seedRead)
open SourceEnclosure (sourceAngles)
/-- All source and target readouts use the same physically corrected phase. -/
theorem physical_coordinates
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (w : Fin 4 → ℝ) (sphere : ∑ i, (w i)^2 = sourceRadius^2)
    (hit : (caps 1).Hits sourceRadius w) :
    ∃ Q : Phase, Hadamard6.IsHadamard (phaseMat (nativePhase Q)) ∧ InTube Q w ∧
      (∀ j, SideGram.cis (((fun i => ((MUB6Joint.MixedFourier.Pilot.chart 0).theta i : ℝ)) +
        ((Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 0).frame).mulVec w) j) =
        SideGram.cis (seedRead j Q)) ∧
      ‖flatten Q - flatten (NormalGram.lift Group00.seed2346.phases) -
        flatten (tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w))‖ <
        (Group00.seed2346.normal : ℝ) ∧
      (∑ i, ((targetRead Q + targetOffset Real.pi) i)^2) < 1 := by
  obtain ⟨H,q,f,base,first,physical,rectangle,close,graph⟩ := Cap2346SmallGraph.physical_graph control
  let p : Parameters := WithLp.toLp 2 w
  have norm_p : ‖p‖ ≤ sourceRadius := by
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sphere.le
  have pin : p ∈ closedBall 0 (Group00.seed2346.radius : ℝ) := by
    change dist p 0 ≤ sourceRadius
    simpa only [dist_zero_right] using norm_p
  obtain ⟨small,gram_eq,angles,budget⟩ := graph p pin
  let z := f p
  let Q := chart (horizontal q) tangentFrame phaseHessian p z
  have gram_Q : gram Q = (6 : ℂ) • 1 := gram_eq
  have had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)) := native_hadamard Q gram_Q
  have affine : InTube Q w := from_phase_budget Q w budget
  have center : ‖flatten (horizontal q - storedPhase)‖ ≤ (1/480000 : ℝ) := close
  have correction : ‖targetRead (normalCombination fun j => z j)‖ ≤
      (21450745506647/375000000000000 : ℝ) := by
    have reads : targetRead (normalCombination fun j => z j) = action normal_output z :=
      normal_read z
    rw [reads]
    exact (Cap2346WeightedOnBall.correction q H base first physical rectangle p norm_p z
      small.le gram_Q).trans (by norm_num)
  have target_inside : ∑ i, ((targetRead Q + targetOffset Real.pi) i)^2 < 1 :=
    transfer_inside (horizontal q) w z sphere hit center correction
  refine ⟨Q,had,affine,?_,budget,target_inside⟩
  intro j
  simpa only [sourceAngles, Matrix.mulVec, dotProduct, Pi.add_apply, p, WithLp.ofLp_toLp] using angles j

#print axioms physical_coordinates
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_coordinates do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
