from time import sleep
from continue_proofs_dec03 import build,t

key='group00-2346-weighted-residual-fifth-and-normal-third'
log=t/(key+'.log')
mark=log.with_suffix('.exit')
while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
           and mark.read_text().strip()=='0'):
    sleep(20)
build('group00-2346-weighted-first-and-zero-jet-physical-taylor',t/'group00-geometry-qa',
      ['MUB6Joint.PilotBox.Cap2346WeightedTaylor'],4)
