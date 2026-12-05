from pathlib import Path
import shutil,sys
from continue_proofs_dec03 import build,t
p=t/'group00-geometry-qa';src=t/'pilot-signed-physical/MUB6Joint/SideSigns';n=sys.argv[1]
for f in list(src.glob('*.lean')):
 if f.name in ['Native.lean']:continue
 shutil.copy2(f,p/'MUB6Joint/SideSigns'/f.name)
build('pilot-signed-kernel-pass'+n,p,['MUB6Joint.SideSigns.Spectrum','MUB6Joint.SideSigns.Box','MUB6Joint.SideSigns.Bounds','MUB6Joint.SideSigns.Physical','MUB6Joint.SideSigns.Seed2346Right.Trig00'])
