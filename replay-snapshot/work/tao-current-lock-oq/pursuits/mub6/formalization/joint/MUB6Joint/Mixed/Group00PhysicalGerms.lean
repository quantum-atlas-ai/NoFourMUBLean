import MUB6Joint.Mixed.Group00Germs
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.PilotGerms
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Orientation SideGram Neighborhood
open SideGerm (Parameter)
open FourierPilot (Physical complete_roots)
open PublishedFlat.Physical (whole whole_continuous)
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)

/-- A physical analytic-side completion through both prescribed center boxes, in any source affine frame. -/
def PhysicalGerm (a b : Side) (θ : Fin 4 → ℚ) (c d : Fin 6 → ℚ) : Prop :=
  ∀ m : SeedMatrix, ∃ h v : Parameters → Space,
    h 0 ∈ closedBall (rationalPoint c) a.ε ∧ v 0 ∈ closedBall (rationalPoint d) b.ε ∧
    ContinuousAt (fun p => whole (sourceAngles (rationalPoint θ) m p) (h p) (v p)) 0 ∧
    ∀ᶠ p in 𝓝 (0 : Parameters), Physical (whole (sourceAngles (rationalPoint θ) m p) (h p) (v p))

private theorem join_germs {a b : Side} {θ θ' : Fin 4 → ℚ} {c d : Fin 6 → ℚ}
    (order : transposeSeed (rationalPoint θ) = rationalPoint θ')
    (hori : OrientedGerm a θ c true) (vert : OrientedGerm b θ' d false) :
    PhysicalGerm a b θ c d := by
  obtain ⟨h, ha, hb, _, nearH⟩ := hori
  obtain ⟨v, va, vb, _, nearV⟩ := vert
  rw [← order] at va vb nearV
  have tr : Continuous (transposeSeed (R := ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have vc : ContinuousAt (v ∘ transposeSeed) (rationalPoint θ) := va.continuousAt.comp tr.continuousAt
  have transNear := (tr.continuousAt (x := rationalPoint θ)).tendsto nearV
  have det0 : (B (h (rationalPoint θ))).det ≠ 0 := nearH.self_of_nhds.2.2.1
  have cont := whole_continuous ha.continuousAt vc det0
  have phys : ∀ᶠ u in 𝓝 (rationalPoint θ), Physical (whole u (h u) (v (transposeSeed u))) := by
    filter_upwards [nearH, transNear] with u lr rr
    exact complete_roots lr.2.1 rr.2.1 lr.2.2.1 rr.2.2.1 lr.2.2.2 rr.2.2.2
  intro m
  let angles (p : Parameters) : Parameter := sourceAngles (rationalPoint θ) m p
  have at0 : angles 0 = rationalPoint θ := by
    funext i
    simp [angles, sourceAngles]
  have paramCont : Continuous angles := by
    apply continuous_pi
    intro i
    simp only [angles, sourceAngles]
    fun_prop
  have tend : Tendsto angles (𝓝 0) (𝓝 (rationalPoint θ)) := by
    rw [← at0]
    exact paramCont.continuousAt.tendsto
  refine ⟨h ∘ angles, (v ∘ transposeSeed) ∘ angles, ?_, ?_, ?_, ?_⟩
  · change h (angles 0) ∈ _
    rw [at0]
    exact ball_subset_closedBall hb
  · change v (transposeSeed (angles 0)) ∈ _
    rw [at0]
    exact ball_subset_closedBall vb
  · change Tendsto (fun p => whole (angles p) (h (angles p)) (v (transposeSeed (angles p)))) (𝓝 0)
        (𝓝 (whole (angles 0) (h (angles 0)) (v (transposeSeed (angles 0)))))
    rw [at0]
    exact cont.tendsto.comp tend
  · exact tend phys

section
open Trig.Record2346

/-- An exact complex Hadamard germ through the original horizontal and vertical root boxes at seed 2346. -/
theorem physical2346 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal2346 vertical2346

end

section
open Trig.Record2569

/-- An exact complex Hadamard germ through the original horizontal and vertical root boxes at seed 2569. -/
theorem physical2569 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal2569 vertical2569

end

section
open Trig.Record2598

/-- An exact complex Hadamard germ through the original horizontal and vertical root boxes at seed 2598. -/
theorem physical2598 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal2598 vertical2598

end

section
open Trig.Record2634

/-- An exact complex Hadamard germ through the original horizontal and vertical root boxes at seed 2634. -/
theorem physical2634 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal2634 vertical2634

end

#print axioms physical2346
#print axioms physical2569
#print axioms physical2598
#print axioms physical2634
run_cmd do
  for decl in #[``physical2346, ``physical2569, ``physical2598, ``physical2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.PilotGerms
