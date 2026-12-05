from time import sleep
from continue_proofs_dec03 import build,t

def accepted(key):
    log=t/(key+'.log')
    mark=log.with_suffix('.exit')
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and mark.read_text().strip()=='0')

inputs=['group00-2346-original-exact-weighted-center-tensors',
        'group00-2346-weighted-first-and-zero-jet-physical-taylor',
        'group00-2346-weighted-hessian-at-the-original-ball',
        'group00-2346-corrected-weighted-jet-budget']
while not all(map(accepted,inputs)):
    sleep(20)
build('group00-2346-weighted-normal-correction-on-original-ball',t/'group00-geometry-qa',
      ['MUB6Joint.PilotBox.Cap2346WeightedOnBall'],8)
