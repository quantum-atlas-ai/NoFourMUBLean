"""Use the same actual Fourier center to instantiate the frozen normal Gram rank proof."""
import json
from time import sleep
from stage_published_fourier_actual_centers_dec05 import accepted
from stage_published_fourier_center_rectangles_dec05 import (
    build, checked, gauges, outer, project, put,
)


def stage(data):
    for pos, key in enumerate(data):
        group = f'Group{pos//4:02}'
        seed = f'Seed{int(key):04}'
        put('ActualFrozen'+key, [f'{outer}.Actual{key}', f'{outer}.Frozen{key}',
                                'MUB6Joint.PilotBox.EntryError', 'Mathlib.Tactic.NormNum'], f'{outer}.{seed}', f'''open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record{int(key):04}
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open StoredJacobian (frozenJac)

/-- The original physical center and its continuous family use a nonsingular frozen normal Jacobian. -/
theorem actual_frozen (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift {group}.seed{key}.phases)) ≤ 1/480000 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      (∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p))) ∧
      let A := frozenJac (NormalBasis.horizontal q)
      (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A = 1 := by
  obtain ⟨h,v,q,hb,vb,base,gap,hc,near⟩ := actual_center m
  exact ⟨h,v,q,hb,vb,base,gap,hc,near,
    frozen_gram _ (Actual.entry_error (gap.trans (by norm_num)))⟩

''' + checked(['actual_frozen']))


if __name__=='__main__':
    data=json.loads(gauges.read_bytes())['records']
    stage(data)
    required=('published-fourier-group04-same-physical-center-and-phase-lift',
              'published-fourier-group04-frozen-center-grams')
    while not all(map(accepted,required)):
        sleep(30)
    build('published-fourier-group04-frozen-grams-at-the-same-actual-centers',project,
          [f'{outer}.ActualFrozen{i}' for i in list(data)[16:20]],6)
