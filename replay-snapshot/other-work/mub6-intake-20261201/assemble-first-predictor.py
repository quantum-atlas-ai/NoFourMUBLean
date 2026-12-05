import json
from hashlib import sha256
from pathlib import Path
import re
w=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-library-20261201')
d=Path('/home/agony/.qatlas-lean-lib/tmp/oq-mub6-kernel-20261201')
t=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201')
def p(root,n): return root/'QatlibOpenQuestions/OpenQuestions/MUB6'/f'SeedAtlas{n}.lean'
base=d/'.lake/oq-mub6-check/FirstTruePhysicalCurvature.lean'
sources=[p(d,'PredictorJets'),p(d,'PredictorRemainder'),p(d,'ProjectedPredictor'),p(w,'FirstProjectionCancellation'),p(w,'FirstProjectedJets')]
def hash_(s): return sha256(s.encode()).hexdigest()
base_text=base.read_text()
names=set(re.findall('^public import (\S+)',base_text,re.M))
sections=[]
for source in sources:
    contents=source.read_text()
    names.update(v for v in re.findall('^(?:public )?import (\S+)',contents,re.M) if not v.startswith('QatlibOpenQuestions.'))
    sections.append('section\n'+contents.split('@[expose] public section',1)[1]+'\nend\n')
imports='\n'.join('public import '+s for s in sorted(names))
body=base_text[base_text.index('@[expose] public section'):]
all_source='module\n'+imports+'\n'+body+'\n'+'\n'.join(sections)
out=w/'.lake/oq-first-predictor/ActualFirstProjectedJets.lean'
out.write_text(all_source)
(t/'first-projection-inputs.json').write_text(json.dumps({'previous_entire_curvature_closure_sha256':hash_(base_text),'modules':{s.name:hash_(s.read_text()) for s in sources},'source_bundle_sha256':hash_(all_source)},indent=2)+'\n')
