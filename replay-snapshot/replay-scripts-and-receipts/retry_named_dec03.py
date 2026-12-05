from pathlib import Path
import sys
from continue_proofs_dec03 import build, group00, strict_charts, w, q, t, e, script
mode=sys.argv[1]
if mode=='strict':
 p=t.parent/'mub6-fourier-strict-20261203/.lake/mub6-joint/work/package'
 build('strict-phase-grid-repaired',p,['MUB6Joint.FourierPhaseGrid'])
 strict_charts()
elif mode=='sign':
 build('pilot-signed-kernel-pass2',t/'group00-geometry-qa',['MUB6Joint.SideSigns.Spectrum','MUB6Joint.SideSigns.Box','MUB6Joint.SideSigns.Bounds','MUB6Joint.SideSigns.Seed2346Right.Trig00'])
