from time import sleep
from continue_proofs_dec03 import build,t


def accepted(key):
    log=t/(key+'.log')
    mark=log.with_suffix('.exit')
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and mark.read_text().strip()=='0')


inputs=['group00-2346-weighted-exact-mass-'+key for key in ('cubic','quartic','mixed','qjac')]
inputs.extend(['group00-2346-exact-normal-readout-operator', 'group00-2346-split-exact-mixed-physical-binding'])
while not all(map(accepted,inputs)):
    sleep(20)
build('group00-2346-original-exact-weighted-center-tensors',t/'group00-geometry-qa',
      ['MUB6Joint.PilotBox.Cap2346CenterWeightedTensors'],8)
