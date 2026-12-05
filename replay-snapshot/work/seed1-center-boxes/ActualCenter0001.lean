import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOnePhysicalCenter
import MUB6Joint.PilotBox.EntryError
import MUB6Joint.PilotBox.Gauge0001
import MUB6Joint.PilotGram.Stored0001
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.ActualCenter0001
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record0001
open MUB6Joint.PilotBox.Seed0001

/-- The exact seed 1 center is a physical Hadamard with a matching stored phase lift
and positive definite Gram of the frozen normal Jacobian. -/
theorem center : ∃ (h v : Space) (q : Matrix S S ℝ),
    h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
    v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
    FourierPilot.Physical (whole (rationalPoint horizontalTheta) h v) ∧
    whole (rationalPoint horizontalTheta) h v = GramContinuation.phaseMatrix6 q ∧
    Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18 ∧
    let A := StoredJacobian.frozenJac (NormalBasis.horizontal q)
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  obtain ⟨h,v,hb,vb,_,_,_,_,phys⟩ := SeedOnePhysicalCenter.physical
  obtain ⟨q,phase,gap⟩ := center_gauge _ _ hb vb
  have equality : whole (rationalPoint horizontalTheta) h v = GramContinuation.phaseMatrix6 q := by
    ext i j
    have entry := phase i j
    rw [phys.1 i j,Complex.ofReal_one,one_mul] at entry
    exact entry.symm
  exact ⟨h,v,q,hb,vb,phys,equality,gap,MUB6Joint.PilotGram.Stored0001.physical_gram _ (entry_error gap)⟩

#print axioms center
run_cmd do
  for ax in ← Lean.collectAxioms ``center do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.ActualCenter0001
