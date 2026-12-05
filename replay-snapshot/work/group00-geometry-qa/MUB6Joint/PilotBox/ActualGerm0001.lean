import MUB6Joint.PilotBox.EntryError
import MUB6Joint.PilotBox.Gauge0001
import MUB6Joint.PilotGram.Stored0001
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOneGerm
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.ActualGerm0001
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record0001
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open SeedOneGerm MUB6Joint.PilotBox.Seed0001
open QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot
open MUB6Joint.PilotGram

/-- A physical family through the original boxes with a centered phase lift and a nonsingular frozen normal Gram. -/
theorem germ (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      (whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      (∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p))) ∧
      let A := StoredJacobian.frozenJac (NormalBasis.horizontal q)
      (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  obtain ⟨h,v,hb,vb,hc,near⟩ := physical_germ m
  obtain ⟨q,phase,gap⟩ := MUB6Joint.PilotBox.Seed0001.center_gauge _ _ hb vb
  have units := near.self_of_nhds.1
  have origin : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext j
    simp [sourceAngles]
  rw [origin] at units
  have base : whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q := by
    ext i j
    have liftEq := phase i j
    rw [units i j,Complex.ofReal_one,one_mul] at liftEq
    exact liftEq.symm
  exact ⟨h,v,q,hb,vb,base,gap,hc,near,Stored0001.physical_gram _ (entry_error gap)⟩

#print axioms germ
run_cmd do
  for ax in ← Lean.collectAxioms ``germ do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.ActualGerm0001
