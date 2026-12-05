from pathlib import Path
import time
from continue_proofs_dec03 import t,w,build,done
p=t/'group00-geometry-qa';st=t/'four-center-rectangles';q=p/'MUB6Joint/PilotBox'
def put(n,s):
    for d in [q,st]:
        f=d/(n+'.lean')
        if not f.exists() or f.read_text()!=s:f.write_text(s)
head='''import MUB6Joint.PilotBox.Gauge
import MUB6Joint.Mixed.Group00PhysicalGerms
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Actual
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open MUB6Joint.MixedFourier.PilotGerms

/-- A horizontal Frobenius bound implies every pointwise bound used by the frozen derivative. -/
theorem entry_error {q : Matrix S S ℝ} {stored : Matrix S S ℚ}
    (bound : Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18) (i j : S) :
    |NormalBasis.horizontal q i j-(stored i j:ℝ)| ≤ 1/131072 := by
  let M := NormalBasis.horizontal q-lift stored
  have a : (M i j)^2 ≤ ∑ k, (M i k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ j)
  have b : (∑ k, (M i k)^2) ≤ sqMass M :=
    Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun k _ => sq_nonneg (M u k)) (Finset.mem_univ i)
  change |M i j| ≤ _
  calc |M i j| = Real.sqrt ((M i j)^2) := (Real.sqrt_sq_eq_abs _).symm
       _ ≤ Real.sqrt (sqMass M) := Real.sqrt_le_sqrt (a.trans b)
       _ ≤ 1/2^18 := bound
       _ ≤ 1/131072 := by norm_num

end MUB6Joint.PilotBox.Actual
'''
put('EntryError',head)
for i in (2346,2569,2598,2634):
    root='QatlibOpenQuestions.MUB6.SeedAtlas'
    s=f'''import MUB6Joint.PilotBox.EntryError
import MUB6Joint.PilotBox.Gauge{i}
import MUB6Joint.PilotGram.Stored{i}
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Actual
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record{i}
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open MUB6Joint.MixedFourier.PilotGerms
open MUB6Joint.PilotGram

/-- A physical family through the original boxes with a centered phase lift and a nonsingular frozen normal Gram. -/
theorem seed{i} (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      (whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift Group00.seed{i}.phases)) ≤ 1/2^18 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      (∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p))) ∧
      let A := StoredJacobian.frozenJac (NormalBasis.horizontal q)
      (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  obtain ⟨h,v,hb,vb,hc,near⟩ := physical{i} m
  obtain ⟨q,phase,gap⟩ := MUB6Joint.PilotBox.Seed{i}.center_gauge _ _ hb vb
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
  exact ⟨h,v,q,hb,vb,base,gap,hc,near,Stored{i}.physical_gram _ (entry_error gap)⟩

#print axioms seed{i}
run_cmd do
  for ax in ← Lean.collectAxioms ``seed{i} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end MUB6Joint.PilotBox.Actual
'''
    put('Actual'+str(i),s)
while not done('original-four-quantitative-gauge'):time.sleep(20)
build('actual-fourier-frobenius-entry-control',p,['MUB6Joint.PilotBox.EntryError'],8)
for i in (2346,2569,2598,2634):
    while not done('original-physical-phase-gauge-'+str(i)) or not done('pilot-actual-frozen-gram-'+str(i)):time.sleep(20)
    build('genuine-center-physical-gram-'+str(i),p,['MUB6Joint.PilotBox.Actual'+str(i)],8)
