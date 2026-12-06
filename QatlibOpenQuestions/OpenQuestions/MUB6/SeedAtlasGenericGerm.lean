module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasOrientedRootFromChecks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# Generic physical Hadamard germ from two checked original side tubes
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm
open QatlibOpenQuestions.MUB6.SeedSide
open Center Orientation SideGerm Trig Metric Filter
open scoped Topology

/-- Equations, nonzero side determinant and the specified sign hold throughout a neighborhood of the source center. -/
def OrientedGerm (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (positive : Bool) : Prop :=
  ∃ s : Parameter → Space, AnalyticAt ℝ s (rationalPoint θ) ∧
    s (rationalPoint θ) ∈ ball (rationalPoint p) c.ε ∧ equations (rationalPoint θ) (s (rationalPoint θ)) = 0 ∧
    ∀ᶠ u in 𝓝 (rationalPoint θ), s u ∈ ball (rationalPoint p) c.ε ∧ equations u (s u) = 0 ∧
      (sideMatrix (phase (s u))).det ≠ 0 ∧
        (if positive then 0 < (signature (sideMatrix (phase (s u)))).im else (signature (sideMatrix (phase (s u)))).im < 0)

theorem checked_germ (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (s t : AngleTable) (o : Bool)
    (hc : c.check = true) (tight : (SideGerm.tight c).check = true)
    (hs : anglesMatch s sideExponents p = true) (ht : anglesMatch t seedExponents θ = true)
    (hf : fitsResidual c s t = true) (hj : fitsTube c s = true)
    (hm : entryAnglesMatch s p = true) (ho : orientationCheck c s o = true) : OrientedGerm c θ p o := by
  obtain ⟨g, analytic, center, eqn, near⟩ := germ_in_tube c hc tight (rationalPoint θ) (rationalPoint p)
    (residual_contains c θ p s t hs ht hf) (tube_contains c p s hs hj)
  refine ⟨g, analytic, center, eqn, ?_⟩
  filter_upwards [near] with y hy
  exact ⟨hy.1, hy.2, orientation_in_ball c s p o hm ho (g y) (ball_subset_closedBall hy.1)⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide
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

theorem join_germs {a b : Side} {θ θ' : Fin 4 → ℚ} {c d : Fin 6 → ℚ}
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


#print axioms checked_germ
#print axioms join_germs
run_cmd do
  for decl in #[``checked_germ, ``join_germs] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm
