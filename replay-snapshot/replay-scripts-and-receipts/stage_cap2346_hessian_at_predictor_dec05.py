from time import sleep
from continue_proofs_dec03 import t, build

key = 'group00-2346-weighted-hessian-shift'
log = t/(key+'.log')
marker = log.with_suffix('.exit')
while not (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
           and marker.read_text().strip() == '0'):
    sleep(25)
build('group00-2346-weighted-hessian-at-physical-predictor', t/'group00-geometry-qa',
      ['MUB6Joint.PilotBox.Cap2346HessianAtPredictor'], 4)
