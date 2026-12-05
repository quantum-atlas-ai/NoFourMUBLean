"""Put the complete mixed consumer closure in its joint QA before compiling the native side-signature formula."""
from pathlib import Path
import os,re,shutil,sys
from continue_proofs_dec03 import t,w,strict
src=w/'pursuits/mub6/formalization/joint'
joint=strict/'.lake/mub6-joint/work/package'
todo=['MUB6Joint.Mixed.Group00Charts','MUB6Joint.Mixed.FourierChecked',
      'QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace','QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentEval']
visited={}
while todo:
 name=todo.pop()
 if name in visited:continue
 file=Path(*name.split('.')).with_suffix('.lean')
 native=name.startswith('MUB6Joint.')
 orig=(src if native else w)/file
 if not orig.is_file():
  print('no file',name);continue
 dest=(joint if native else strict)/file
 if dest.exists() and dest.read_bytes()!=orig.read_bytes(): print('existing different',name)
 else:visited[name]=(orig,dest)
 todo.extend(m for m in re.findall(r'^(?:public )?import ([\w.]+)',orig.read_text(),re.M) if m.startswith(('QatlibOpenQuestions.','MUB6Joint.')))
print(len(visited),'compatible release sources;',sum(not dst.exists() for _,dst in visited.values()),'new')
for src,dst in visited.values():
 if dst.is_file():continue
 dst.parent.mkdir(parents=True,exist_ok=True)
 tmp=dst.with_suffix('.lean.staging');shutil.copy2(src,tmp);os.replace(tmp,dst)
