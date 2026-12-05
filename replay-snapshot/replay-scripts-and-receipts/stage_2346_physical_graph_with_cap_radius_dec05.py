"""Keep the cap's normal radius on the actual physical continuation for seed 2346."""
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build, t, strict
from extend_four_sc175_with_audited_window_dec05 import verified

source = t / "group00-geometry-qa"
joint = t / "sc175-upper-four-source-joint-70cd56c9"
old = strict / ".lake/mub6-joint/work/package"
prefix = "MUB6Joint.PilotBox."
pilot = Path("MUB6Joint/PilotBox")

body = """import MUB6Joint.PilotBox.Cap2346SmallBall
import MUB6Joint.PilotBox.PublishedTangent
import MUB6Joint.PilotBox.Gauge2346
import MUB6Joint.PilotBox.PhysicalWeights
import MUB6Joint.Mixed.Group00PhysicalGerms
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346SmallGraph
open Matrix Metric Filter
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Trig.Record2346 GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor
open scoped Topology
open SourceChartCoordinates
open SourceEnclosure (sourceAngles source_graph_in_tube)
open MatchedPhaseError (flatten quadratic tangent)
open PublishedFlat.Physical (whole)
open NormalBasis (horizontal)
open SideGram (B C E)
open Cap2346SmallBall (limits)
open FrobeniusPhysicalBall2346 (w u h CenterJets)

private noncomputable abbrev m : SeedMatrix := (Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 0).frame

/-- The original seed chart has a single physical correction in the smaller tube,
at the exact source radius and with the original affine phase error budget. -/
theorem physical_graph (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) → CenterJets H) :
    ∃ (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase) (f : Parameters → Normal),
      H = phaseMatrix6 q ∧ (∀ i, H i 0 = 1) ∧ FourierPilot.Physical H ∧
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) ∧
      ‖flatten (horizontal q - NormalGram.lift Group00.seed2346.phases)‖ ≤ (1/480000 : ℝ) ∧
      ∀ p ∈ closedBall 0 (Group00.seed2346.radius : ℝ),
        let phase := chart (horizontal q) u h p (f p)
        ‖f p‖ < (59/50000 : ℝ) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles (rationalPoint horizontalTheta) m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase - flatten (NormalGram.lift Group00.seed2346.phases) -
          flatten (tangent (Envelope.directions Group00.seed2346) p)‖ < (Group00.seed2346.normal : ℝ) := by
  obtain ⟨hr,vr,hb,vb,regular,near⟩ := MUB6Joint.MixedFourier.PilotGerms.physical2346 m
  obtain ⟨q,phase,gap⟩ := MUB6Joint.PilotBox.Seed2346.center_gauge_tighter _ _ hb vb
  let H := whole (rationalPoint horizontalTheta) (hr 0) (vr 0)
  have origin : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext i
    simp [sourceAngles]
  have phys : FourierPilot.Physical H := by
    simpa only [origin, H] using near.self_of_nhds
  have base : H = phaseMatrix6 q := by
    ext i j
    have value := phase i j
    change (‖H i j‖ : ℂ) * CenterPhaseLift.unitPhase (q i j) = H i j at value
    rw [phys.1 i j, Complex.ofReal_one, one_mul] at value
    exact value.symm
  have inside := MUB6Joint.PilotBox.Seed2346.physical _ _ hb vb
  have first : ∀ i, H i 0 = 1 := PhysicalWeights.first_column _ _ _
  obtain ⟨a,columns,adjustment⟩ := PublishedTangent.seed2346
  have tangent_eq : tangentColumn m a = u := funext columns
  have estimates := Cap2346SmallBall.estimates H q base first phys (control H inside)
  have accept := Cap2346SmallBudget.accepted
  have start : whole (sourceAngles (rationalPoint horizontalTheta) m 0) (hr 0) (vr 0) = phaseMatrix6 q := by
    rw [origin]
    exact base
  have local_phys : ∀ᶠ p in 𝓝 (0 : Parameters),
      (∀ i j, ‖whole (sourceAngles (rationalPoint horizontalTheta) m p) (hr p) (vr p) i j‖ = 1) ∧
      whole (sourceAngles (rationalPoint horizontalTheta) m p) (hr p) (vr p) *
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (hr p) (vr p))ᴴ = (6 : ℂ) • (1 : CM) :=
    near.mono fun _ v => ⟨v.1,v.2.1⟩
  obtain ⟨f,_,_,_,_,spec⟩ := source_graph_in_tube limits accept.1 .direct w q
    (rationalPoint horizontalTheta) m a QuadraticFrameNorm.columns2346 (fun p => B (hr p))
    (fun p => C (vr p))
    (fun p => ForcedCompletion.forced (B (hr p)) (C (vr p)) (E (sourceAngles (rationalPoint horizontalTheta) m p)))
    (by simpa only [tangent_eq] using estimates.1) (by simpa only [tangent_eq] using estimates.2)
    regular start local_phys
  have gap_norm : ‖flatten (horizontal q - NormalGram.lift Group00.seed2346.phases)‖ ≤ (1/480000 : ℝ) := by
    rw [ObservedSides.flatten_norm]
    exact gap
  refine ⟨H,q,f,base,first,phys,inside,gap_norm,?_⟩
  intro p hp
  have hp' : p ∈ closedBall 0 (limits.r : ℝ) := by simpa only [accept.2.1] using hp
  obtain ⟨tube,_,gram_eq,read⟩ := spec p hp'
  have tube_radius : (limits.tau : ℝ) = 59/50000 := by
    norm_num [limits, Cap2346SmallBudget.limits, Cap2346SmallBudget.entry,
      QuadraticScalars.ofDirect, FrobeniusBudget.update]
  have size : ‖f p‖ < (59/50000 : ℝ) := by
    simpa only [mem_ball, dist_zero_right, tube_radius] using tube
  refine ⟨size,by simpa only [tangent_eq] using gram_eq,by simpa only [tangent_eq] using read,?_⟩
  have frame_bound : (NormalBasis.frameBound : ℝ) ≤ (limits.x : ℝ) := by
    norm_num [limits, Cap2346SmallBudget.limits, QuadraticScalars.ofDirect, NormalBasis.frameBound]
  have hp_norm : ‖p‖ ≤ (limits.r : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hp'
  have beta_eq : (NormalBasis.frameBound : ℝ) * (990943/65536 : ℝ) = (limits.beta : ℝ) := by
    norm_num [limits, Cap2346SmallBudget.limits, Cap2346SmallBudget.entry, FrobeniusBudget.update,
      QuadraticNumeric.seed2346, QuadraticScalars.ofDirect, NormalBasis.frameBound]
  have curvature : ‖flatten (quadratic h p)‖ ≤ (limits.beta : ℝ) * (limits.r : ℝ)^2 := by
    have c := QuadraticFrameNorm.phase_quad2346 p
    rw [beta_eq] at c
    exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_norm 2)
      (by rw [← beta_eq]; positivity))
  have center : ‖flatten (horizontal q) - flatten (NormalGram.lift Group00.seed2346.phases)‖ ≤ (limits.gapP : ℝ) := by
    rw [← map_sub]
    exact gap_norm.trans (by norm_num [limits, Cap2346SmallBudget.limits, QuadraticScalars.ofDirect])
  have gapU : (limits.gapU : ℝ) = 1/1073741824 := by
    norm_num [limits, Cap2346SmallBudget.limits, QuadraticScalars.ofDirect]
  have tang : ‖flatten (tangent u p) - flatten (tangent (Envelope.directions Group00.seed2346) p)‖ ≤
      (limits.r : ℝ)*(limits.gapU : ℝ) := by
    simpa only [tangent_eq, accept.2.1,gapU] using adjustment p hp
  have fit := MatchedPhaseError.phase_error_of_frame_le limits accept.1 frame_bound (horizontal q)
    (NormalGram.lift Group00.seed2346.phases) u (Envelope.directions Group00.seed2346) h p (f p)
    (ball_subset_closedBall tube) curvature center tang
  simpa only [accept.2.2] using fit

#print axioms physical_graph
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_graph do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346SmallGraph
"""


def stage():
    dst = joint/pilot/"Cap2346SmallGraph.lean"
    dst.write_text(body)


if __name__ == "__main__":
    stage()
    gate = "group00-2346-cap-uniform-estimates-on-the-smaller-normal-tube"
    while not verified(gate):
        sleep(25)
    for name in ("Cap2346SmallBudget","Cap2346SmallBall"):
        dest = joint/pilot/(name+".lean")
        data = (source/pilot/(name+".lean")).read_bytes()
        if dest.is_file():
            assert dest.read_bytes()==data
        else:
            dest.write_bytes(data)
    build("group00-2346-cap-physical-continuation-retains-the-smaller-normal-radius", joint,
          [prefix+"Cap2346SmallGraph"],8)
