"""Check the 2346 cap transfer after both exact component builds have succeeded."""
from time import sleep
from continue_proofs_dec03 import t, build

keys = ['group00-2346-exact-affine-error-from-the-physical-coefficients',
        'group00-2346-cap-published-affine-residual-bounded']
def success(key):
    log=t/(key+'.log')
    mark=log.with_suffix('.exit')
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and mark.read_text().strip()=='0')
while not all(map(success,keys)):
    sleep(25)
build('group00-2346-the-original-cap-consumes-the-physical-predictor',
      t/'group00-geometry-qa',['MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer'],4)
