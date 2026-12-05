from time import sleep
from continue_proofs_dec03 import build,t

def accepted(key):
    log=t/(key+'.log')
    mark=log.with_suffix('.exit')
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and mark.read_text().strip()=='0')

inputs=['group00-2346-weighted-normal-correction-on-original-ball',
        'group00-2346-the-original-cap-consumes-the-physical-predictor']
while not all(map(accepted,inputs)):
    sleep(20)
build('group00-2346-original-cap-enters-2711-at-actual-gram-root',t/'group00-geometry-qa',
      ['MUB6Joint.PilotBox.Cap2346AffineResidual.OriginalTransfer'],8)
