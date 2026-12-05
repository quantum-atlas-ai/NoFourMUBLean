"""Reproduce the four genuine cap families selected by the checked Fourier charts."""
from pathlib import Path
import json,gzip,sys
w,t=map(Path,sys.argv[1:3]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_seed_atlas_polar_shards import emit
from assemble_phase_atlas_polar import inspect
from cover_seed_atlas_spheres import load_cert,read_caps
from check_seed_atlas_cap_rows import ATLAS
rows=load_cert(ATLAS)['seeds'];expected=json.load(gzip.open(w/'pursuits/mub6/notes/phase-atlas-polar-lean-inputs.json.gz'))['records']
root=t/'group00-source-caps';root.mkdir(exist_ok=True)
info=[]
for i in [2346,2569,2598,2634]:
 tag=f'Seed{i:04}';mod=emit(root,'seed',i,rows[i],128,8,16);assert inspect(root/tag)==expected[tag]
 info.append((i,len(read_caps(rows[i])),tag,mod))
(root/'charts.json').write_text(json.dumps(info,indent=2)+'\n');print('Published cap counts:',[(i,c) for i,c,_,_ in info])
