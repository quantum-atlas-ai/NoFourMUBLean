"""Join the original analytic roots, completed rectangle, and quantitative phase lift."""
import json
from time import sleep
from stage_published_fourier_center_rectangles_dec05 import (
    base, build, checked, gauges, install, outer, project, put, t,
)


def stage(data):
    for position, key in enumerate(data):
        s = f'Seed{int(key):04}'
        group = f'Group{position//4:02}'
        germ = f'{base}.PublishedGerms.{group}'
        install(germ)
        put('Actual'+key, [f'{outer}.Gauge{key}', germ], f'{outer}.{s}', f'''open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record{int(key):04}
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)

/-- The original analytic Hadamard family uses the same completed center as the certified phase lift. -/
theorem actual_center (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift {group}.seed{key}.phases)) ≤ 1/480000 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      ∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) := by
  obtain ⟨h,v,hb,vb,hc,near⟩ := PublishedGerms.{group}.germ{key} m
  obtain ⟨q,phase,gap⟩ := center_gauge _ _ hb vb
  have units := near.self_of_nhds.1
  have origin : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext j
    simp [sourceAngles]
  rw [origin] at units
  have base : whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q := by
    ext i j
    have liftEq := phase i j
    rw [units i j, Complex.ofReal_one, one_mul] at liftEq
    exact liftEq.symm
  exact ⟨h,v,q,hb,vb,base,gap,hc,near⟩

''' + checked(['actual_center']))


def accepted(job):
    log = t/(job+'.log')
    marker = log.with_suffix('.exit')
    return (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and marker.read_text().strip() == '0')


if __name__ == '__main__':
    data = json.loads(gauges.read_bytes())['records']
    stage(data)
    deps = ('published-fourier-group04-quantitative-phase-lifts', 'published-group04-actual-Hadamard-germs')
    while not all(map(accepted, deps)):
        sleep(25)
    build('published-fourier-group04-same-physical-center-and-phase-lift', project,
          [f'{outer}.Actual{i}' for i in list(data)[16:20]], 6)
