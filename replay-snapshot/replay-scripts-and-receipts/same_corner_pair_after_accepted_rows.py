"""Apply the real two reciprocal transfers after an accepted version of the original nineteen physical rows."""
from pathlib import Path
import shutil,time
from continue_proofs_dec03 import w,t,strict,build,done
def any_valid():
 for flag in t.glob('pilot-physical-t0*.exit'):
  if flag.read_text().strip()=='0' and 'AffineCaps.interiors' in flag.with_suffix('.log').read_text():return True
 return False
while not any_valid():time.sleep(15)
p=strict/'.lake/mub6-joint/work/package';s=t/'group00-source-t0'
for f in s.rglob('*.lean'):
 r=f.relative_to(s);d=(p if r.parts[0]=='MUB6Joint' else strict)/r
 if d.exists():assert d.read_bytes()==f.read_bytes(),d
 else:d.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(f,d)
for f in (t/'group00-geometry-qa/QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch').rglob('*.lean'):
 r=f.relative_to(t/'group00-geometry-qa');d=strict/r
 if d.exists():assert d.read_bytes()==f.read_bytes(),d
 else:d.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(f,d)
f=t/'Group00Reciprocal.lean';d=p/'MUB6Joint/Mixed/Group00Reciprocal.lean'
if d.exists():assert d.read_bytes()==f.read_bytes()
else:shutil.copy2(f,d)
build('pilot-physical-reciprocal-pair',p,['MUB6Joint.Mixed.Group00Reciprocal'])
