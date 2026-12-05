"""Complete the three remaining checked physical-center Gram bindings."""
import time
from continue_proofs_dec03 import build,done,t
q=t/'group00-geometry-qa'
for i in (2569,2598,2634):
    key=f'genuine-center-physical-gram-{i}'
    if done(key):
        continue
    while not (done(f'original-physical-phase-gauge-{i}') and done(f'pilot-actual-frozen-gram-{i}')):
        time.sleep(25)
    source=q/'MUB6Joint/PilotBox'/f'Actual{i}.lean'
    assert 'StoredJacobian.frozenJac' in source.read_text()
    assert source.read_bytes()==(t/'four-center-rectangles'/source.name).read_bytes()
    build(key,q,[f'MUB6Joint.PilotBox.Actual{i}'],8)
