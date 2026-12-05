from pathlib import Path
import sys
t=Path(__file__).resolve().parent;w=t.parent/'mub6-single-pursuit-20261203'
src=t/'physical-gram-repro';saved=t/'pilot-gram-kernel/MUB6Joint/PilotGram';sys.path[:0]=[str(src),str(w/'pursuits/mub6/experiments')]
from export_wholeball_stored_jacobian import export as first
from export_fourier_pilot_jacobians import export
assert first().encode()==(w/'QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStoredJacobianData.lean').read_bytes()
out=src/'four-pilots';export(out)
for n in (2346,2569,2598,2634):
 name=f'Stored{n}.lean';assert (out/name).read_bytes()==(saved/name).read_bytes(), name
print('The original first-seed module and four actual pilot modules all reproduce byte-for-byte.')
