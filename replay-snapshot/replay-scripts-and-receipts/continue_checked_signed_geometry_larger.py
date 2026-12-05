from pathlib import Path
import os,sys,shutil,time,json
from continue_proofs_dec03 import w,t,e,build
src=t/'pilot-signed-physical';rel=Path('MUB6Joint/SideSigns');small=t/'group00-geometry-qa';warm=t.parent/'mub6-fourier-strict-20261203';p=warm/'.lake/mub6-joint/work/package'
def put(f,dest):
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():assert f.read_bytes()==dest.read_bytes(),dest
 else:shutil.copy2(f,dest)
def wait_ok(select):
 while not any(f.exists() and f.read_text().strip()=='0' for f in select()):time.sleep(15)
wait_ok(lambda:list(t.glob('pilot-signed-kernel-pass*.exit')))
# The scope below includes genuine physical phase coordinates only after the signed spectrum is proved.
for name in ['Spectrum','Box','Bounds','Physical','Native']:
 put(src/rel/(name+'.lean'),p/rel/(name+'.lean'))
build('native-signature-formula',p,['MUB6Joint.SideSigns.Native'],10)
for n in (2346,2569,2598,2634):wait_ok(lambda:[t/f'source-signs-{n}.exit'])
put(src/rel/'Pilot.lean',small/rel/'Pilot.lean')
build('pilot-signs-eight',small,['MUB6Joint.SideSigns.Pilot'])
# The root OQ worktree of the native package already supplies the four original Fourier charts.
for name in ['Group00Charts','SourceRow','ChartRows/Group00','FourierChart','Core','FourierChecked','FourierMethod']:
 f=Path('MUB6Joint/Mixed')/(name+'.lean');put(w/'pursuits/mub6/formalization/joint'/f,p/f)
for n in [2346,2569,2598,2634]:
 for side in ['Right','Lower']:
  f=rel/(f'Seed{n}{side}.lean');put(small/f,p/f)
for name in ['Pilot','PilotNative','MatchedCharts']:put(src/rel/(name+'.lean'),p/rel/(name+'.lean'))
build('pilot-signs-actual-c1',p,['MUB6Joint.SideSigns.MatchedCharts'],10)
