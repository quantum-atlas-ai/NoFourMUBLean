"""Record the checked original quadratic residuals and cap direction conversion."""
import json

from retain_verified_group00_sources_dec05 import actual, axe, dump, local_imports, notes, successful, white


jobs = (
    ('MUB6Joint.PilotBox.SecondBinding2569','bound','group00-genuine-second-predictor-residuals-2569-2634-kernel'),
    ('MUB6Joint.PilotBox.SecondBinding2634','bound','group00-genuine-second-predictor-residuals-2569-2634-kernel'),
    ('MUB6Joint.PilotBox.Cap2346AffineResidual.Direction','normalized_direction',
     'group00-2346-original-cap-normalized-directions'),
)
copied = {}
path = notes/'fourier-physical-residual-graph.json'
report = json.loads(path.read_bytes())
for module, name, gate in jobs:
    assert successful(gate)
    trace, setup, proof = actual(module,copied)
    scope = module.removesuffix('.Direction')
    theorem = scope+'.'+name
    axioms = axe(trace)[theorem]
    assert set(axioms)==white
    proof.update(theorem=theorem, axioms=axioms, actual_imports=local_imports(module,setup,copied))
    report['proofs'][module]=proof

for destination,payload in copied.items():
    destination.parent.mkdir(exist_ok=True,parents=True)
    destination.write_bytes(payload)
dump(path,report)
for module,_,_ in jobs:
    print(module)
