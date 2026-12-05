"""Discharge the original boundary slot from the common physical phase witness."""
import json
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

project = t / "sc175-upper-four-source-joint-70cd56c9"
root = project / "MUB6Joint/SideSigns"
provider = Path("MUB6Joint/SideSigns/Cap2346PhysicalReadback")
consumer = Path("MUB6Joint/SideSigns/Cap2346Boundary")
module = ".".join(consumer.parts)

header = """import MUB6Joint.SideSigns.Cap2346PhysicalReadback
import MUB6Joint.SideSigns.Cap2346CornerIn
import MUB6Joint.PilotBox.Cap2346Subdiv.TargetChart2711
import MUB6Joint.Mixed.ChartRows.Group08
import MUB6Joint.SideSigns.PilotNative
import MUB6Joint.Mixed.Group00Coverage
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.SideSigns.Cap2346Sides

open Matrix Metric Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual (sourceRadius radius_pos)
open MUB6Joint.PilotBox.Cap2346Subdiv
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open GramContinuation (Phase)
open MatchedPhaseError (flatten tangent)
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (seedRead)

"""

tail = """/-- The real source coordinates on the original 2346 chart, in the released order. -/
private noncomputable abbrev sourceCoordinates (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (fun j => ((MUB6Joint.MixedFourier.Pilot.chart 0).theta j : ℝ)) +
    ((Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 0).frame).mulVec w

/-- The numerically certified target condition depends on the target chart's geometry. -/
private theorem target_corner (S : Mixed.SeedBallCert) (orientation : S.o = 1)
    (radius : S.r = (Group08.seed2711.radius : ℝ))
    (coordinate : ∀ v, S.θ v = (fun i => (row2711.theta i : ℝ)) +
      ((Rat.castHom ℝ).mapMatrix row2711.frame).mulVec v)
    (Q : Phase) (w : Fin 4 → ℝ)
    (hw : ∀ i, |w i| ≤ sourceRadius) (tube : InTube Q w)
    (had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)))
    (inside : ∑ i, ((targetRead Q + targetOffset Real.pi) i)^2 < 1) :
    Mixed.CornerIn S 0 nativeRows nativeCols (phaseMat (nativePhase Q)) := by
  let v := parameter2711 Q
  have norm_eq : wnorm (fun i => v i) = ‖v‖ := by
    simp only [wnorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hlt : wnorm (fun i => v i) < S.r := by
    rw [norm_eq, radius]
    exact parameter_inside Q inside
  have phase_eq : S.θ (fun i => v i) = cornerTheta (gphase 0 (nativePhase Q)) nativeRows nativeCols +
      (2 * Real.pi) • fun i => (capWinding i : ℝ) := by
    rw [coordinate]
    have hcenter : row2711.theta = targetCenter := rfl
    have hframe : row2711.frame = frame2711 := rfl
    funext i
    change (row2711.theta i : ℝ) +
      (((Rat.castHom ℝ).mapMatrix row2711.frame) *ᵥ (fun j => v j)) i = _
    rw [hcenter, hframe, native_readout]
    exact parameter_readout Q i
  have signs := native_signed Q w hw tube had
  have orient : osgn S.o = 1 := by rw [orientation]; norm_num [osgn]
  refine ⟨⟨fun i => v i, hlt, ?_⟩, ?_, ?_⟩
  · rw [leadingBlock_cornerMat_phaseMat, phase_eq, seedOf_add_winding]
  · rw [orient, one_mul]
    linarith only [signs.1]
  · rw [orient, neg_mul, one_mul]
    linarith only [signs.2]

/-- The released first cap from atlas row 2346 to row 2711, in the global boundary predicate. -/
theorem cap1_boundary
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (S : Fin 2775 → Mixed.SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (source_o : (S 2346).o = 1)
    (source_chart : ∀ v, (S 2346).θ v = sourceCoordinates v)
    (target_o : (S 2711).o = 1)
    (target_radius : (S 2711).r = (Group08.seed2711.radius : ℝ))
    (target_chart : ∀ v, (S 2711).θ v = (fun i => (row2711.theta i : ℝ)) +
      ((Rat.castHom ℝ).mapMatrix row2711.frame).mulVec v)
    (w : Fin 4 → ℝ) (hit : (caps 1).Hits sourceRadius w) (radius : wnorm w = sourceRadius) :
    SeedTargetEHolds S Mixed.noRecords E 2346 (.seed (.t1 2711 0 nativeRows nativeCols)) w := by
  have nonneg : 0 ≤ ∑ i : Fin 4, (w i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have sphere : ∑ i, (w i)^2 = sourceRadius^2 := by
    have eq := congrArg (fun x : ℝ => x^2) radius
    simpa only [wnorm, Real.sq_sqrt nonneg] using eq
  obtain ⟨Q,had,tube,angles,error,inside⟩ := physical_coordinates control w sphere hit
  let p : Parameters := WithLp.toLp 2 w
  have pn : ‖p‖ = sourceRadius := by
    rw [EuclideanSpace.norm_eq]
    simpa only [p, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, wnorm] using radius
  have direction (i : Fin 4) : |w i| ≤ sourceRadius := (PiLp.norm_apply_le p i).trans (le_of_eq pn)
  have lead := physical_corner Q (sourceCoordinates w) angles
  have bound := physical_distance Group00.seed2346 Q w error
  have rep := MUB6Joint.SideSigns.Pilot.matches_in_tube 0 (nativePhase Q) 0 w radius.le bound
    (dephase_isHadamard had) (dephase_isDephased had.1) lead (from_dephase had)
  refine ⟨phaseMat (nativePhase Q), ?_, target_corner (S 2711) target_o target_radius target_chart
    Q w direction tube had inside⟩
  rw [source_o, source_chart]
  exact rep.2

/-- The four-chart mixed atlas discharges the published first boundary slot at source index 2346. -/
theorem cap1_atlas
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (x : XExclusion (7/40)) (c1 : ∀ i, MUB6Joint.MixedFourier.Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range MUB6Joint.MixedFourier.Pilot.ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (target_o : (MUB6Joint.MixedFourier.Pilot.rows x c1 other 2711).o = 1)
    (target_radius : (MUB6Joint.MixedFourier.Pilot.rows x c1 other 2711).r = (Group08.seed2711.radius : ℝ))
    (target_chart : ∀ v, (MUB6Joint.MixedFourier.Pilot.rows x c1 other 2711).θ v =
      (fun i => (row2711.theta i : ℝ)) + ((Rat.castHom ℝ).mapMatrix row2711.frame).mulVec v)
    (w : Fin 4 → ℝ) (hit : (caps 1).Hits sourceRadius w)
    (boundary : wnorm w = (MUB6Joint.MixedFourier.Pilot.rows x c1 other 2346).r) :
    SeedTargetEHolds (MUB6Joint.MixedFourier.Pilot.rows x c1 other) Mixed.noRecords E 2346
      (.seed (.t1 2711 0 nativeRows nativeCols)) w := by
  have source : MUB6Joint.MixedFourier.Pilot.rows x c1 other 2346 =
      MUB6Joint.MixedFourier.Pilot.seed 0 x (c1 0) :=
    MUB6Joint.MixedFourier.Pilot.rows_at_fourier x c1 other 0
  apply cap1_boundary control _ E _ _ target_o target_radius target_chart w hit
  · rw [source] <;> rfl
  · intro v
    rw [source] <;> rfl
  · rw [source] at boundary
    exact boundary

#print axioms cap1_boundary
#print axioms cap1_atlas
run_cmd do
  for decl in #[``cap1_boundary, ``cap1_atlas] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
"""


def stage():
    matching = (root / "MatchedCharts.lean").read_text()
    start = matching.index("private theorem from_dephase")
    end = matching.index("/-- To supply C1", start)
    original = (root / "SourceBridge.lean").read_text()
    start_corner = original.index("private theorem physical_corner")
    end_corner = original.index("/-- The four source tangent", start_corner)
    corner = original[start_corner:end_corner].replace("convertMatrix", "nativePhase")
    start_distance = original.index("private theorem physical_distance")
    end_distance = original.index("/-- A physical whole-ball", start_distance)
    distance = original[start_distance:end_distance].replace("convertMatrix", "nativePhase")
    distance = distance.replace("(physicalFrame s) (sourcePoint w)", "(Envelope.directions s) (WithLp.toLp 2 w)")
    distance = distance.replace("physicalFrame,sourcePoint", "Envelope.directions")
    (project / consumer.with_suffix(".lean")).write_text(header + matching[start:end] + corner + distance + tail)


if __name__ == "__main__":
    stage()
    key = "group00-2346-original-cap-physical-source-and-target-readouts"
    while not (verified(key) and (t / "group00-2346-cap1-exact-physical-coordinate-readbacks.json").is_file()):
        sleep(25)
    build("group00-2346-cap1-actual-mixed-global-boundary-field", project, [module], 8)
    receipt = output(project, consumer, "MUB6Joint.SideSigns.Cap2346Sides.cap1_atlas")
    receipt["physical_graph_consumer_sha256"] = exact_import(project, consumer, project, provider)
    receipt["source_index"] = 2346
    receipt["target_index"] = 2711
    (t / "group00-2346-cap1-actual-global-boundary-kernel.json").write_text(
        json.dumps(receipt, indent=2) + "\n"
    )
