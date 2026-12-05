from pathlib import Path
import shutil,re,time
from continue_proofs_dec03 import t,w,strict,build
q=t.parent/'mub6-certified-cubic-20261202';p=strict/'.lake/mub6-joint/work/package';joint=Path('MUB6Joint');kits=w/'pursuits/mub6/formalization/joint';candidates=t/'pilot-signed-physical'
while not any(f.read_text().strip()=='0' for f in t.glob('pilot-signs-actual-c1*.exit')):time.sleep(20)
todo=['MUB6Joint.FirstSeed'];mods=set()
while todo:
 m=todo.pop()
 if m in mods:continue
 mods.add(m);r=Path(*m.split('.')).with_suffix('.lean');is_joint=m.startswith('MUB6Joint.');real=(kits if is_joint else w)/r;dst=(p if is_joint else strict)/r
 if not real.is_file():real=(q/'.lake/mub6-joint/work/package' if is_joint else q)/r
 if not dst.exists():dst.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(real,dst)
 todo.extend(re.findall(r'^(?:public )?import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)',dst.read_text(),re.M))
r=joint/'SideSigns/SourceBridge.lean';shutil.copy2(candidates/r,p/r)
build('pilot-analytic-source-to-matched',p,['MUB6Joint.SideSigns.SourceBridge'])
