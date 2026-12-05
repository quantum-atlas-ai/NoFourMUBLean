"""Check the global Group00 glue when its closed-ball C1 input passes."""

from pathlib import Path
import time

from continue_proofs_dec03 import build,done,t

key='corrected-published-ball-matched-c1-exact-analytic-deps'
while not done(key):
    time.sleep(25)
project=t.parent/'mub6-fourier-strict-20261203/.lake/mub6-joint/work/package'
build('corrected-group00-to-global-coverage',project,['MUB6Joint.Mixed.CorrectedCoverage'],8)
