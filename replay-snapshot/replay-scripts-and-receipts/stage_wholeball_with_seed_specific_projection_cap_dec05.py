"""Reuse the physical whole-ball estimates with the checked per-seed projection caps."""
from time import sleep
from continue_proofs_dec03 import build, t

project = t/'group00-geometry-qa'
folder = project/'MUB6Joint/PilotBox'
key = 'fourier-generic-physical-remainders-with-seed-specific-inverse-norm'


def once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def put(name, text):
    out = folder/f'{name}.lean'
    if not out.is_file() or out.read_text() != text:
        out.write_text(text)


def predictor():
    text = (folder/'PredictorBudget.lean').read_text()
    text = text.replace('namespace MUB6Joint.PilotBox.PredictorBudget',
                        'namespace MUB6Joint.PilotBox.ScaledPredictorBudget')
    text = text.replace('end MUB6Joint.PilotBox.PredictorBudget', 'end MUB6Joint.PilotBox.ScaledPredictorBudget')
    text = once(text, 'import MUB6Joint.PilotBox.QuadraticRayJacobian',
                'import MUB6Joint.PilotBox.ProjectionNormBounds')
    fixed = '    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)'
    assert text.count(fixed)==2
    text = text.replace(fixed,'    (projectionCap : ℝ) (projectionPos : 0 < projectionCap)\n'
                              '    (nw : ProjectionNormBounds.ProjectionBound w projectionCap)')
    for old,new in (('16 * (70','projectionCap * (70'),('16*cMax*(7','projectionCap*cMax*(7')):
        assert text.count(old)==2
        text=text.replace(old,new)
    text=once(text,'QuadraticJetMajorant.fifth w nw','ProjectionNormBounds.fifth w projectionCap projectionPos nw')
    text=once(text,'QuadraticRayJacobian.third_bound w nw',
              'ProjectionNormBounds.third w projectionCap projectionPos nw')
    put('ScaledPredictorBudget',text)


def derivative():
    text = (folder/'TubeJacobianRate.lean').read_text()
    text=once(text,'import MUB6Joint.PilotBox.PredictorBudget\nimport MUB6Joint.PilotBox.DirectNormalVariation',
              'import MUB6Joint.PilotBox.TubeJacobianRate\nimport MUB6Joint.PilotBox.ScaledPredictorBudget')
    text=text.replace('namespace MUB6Joint.PilotBox.TubeJacobianRate',
                      'namespace MUB6Joint.PilotBox.ScaledTubeJacobianRate')
    text=text.replace('end MUB6Joint.PilotBox.TubeJacobianRate','end MUB6Joint.PilotBox.ScaledTubeJacobianRate')
    begin=text.index('/-- Three bounds at the genuine center')
    end=text.index('/-- The original parameter and normal closed balls',begin)
    text=text[:begin]+'open TubeJacobianRate (CenterBounds)\n\n'+text[end:]
    fixed='    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)'
    text=once(text,fixed,'    (projectionCap : ℝ) (projectionPos : 0 < projectionCap)\n'
                        '    (nw : ProjectionNormBounds.ProjectionBound w projectionCap)')
    text=once(text,'16*cap*(7','projectionCap*cap*(7')
    text=once(text,'56*cap^2*tau','(7/2)*projectionCap*cap^2*tau')
    text=once(text, 'PredictorBudget.normal_ray','ScaledPredictorBudget.normal_ray')
    text=once(text,'cap0 j10 j20 nw nwgt','cap0 j10 j20 projectionCap projectionPos nw nwgt')
    text=once(text,'DirectNormalVariation.norm_le w q u h nw nwgt',
              'ProjectionNormBounds.variation w projectionCap projectionPos nw q u h nwgt')
    put('ScaledTubeJacobianRate',text)


predictor()
derivative()
mark,log=(t/(key+ext) for ext in ('.exit','.log'))
while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(25)
if mark.read_text().strip()!='0':
    raise RuntimeError(f'{key} needs repair before checking the composed analytic estimates')
build('fourier-entire-ball-derivative-and-residual-with-seed-specific-norm',project,
      ['MUB6Joint.PilotBox.ScaledTubeJacobianRate'],4)
