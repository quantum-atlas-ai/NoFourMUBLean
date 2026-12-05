"""Use the original atlas exporter on the two pilot seeds connected by reciprocal same-corner caps."""
from pathlib import Path
import json,sys
w,t=map(Path,sys.argv[1:3]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_atlas_transfer_shard import make_shard, check_partition,read_atlas,keys
base=t/'group00-source-t0'
dst=base/'QatlibOpenQuestions/OpenQuestions/MUB6'
dst.mkdir(parents=True,exist_ok=True)
atlas=read_atlas(w/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz')
for n in (2346,2569,2598,2634):
    name=f'PilotT0Seed{n}'
    src=dst/(name+'.lean')
    manifest=base/(name+'.json')
    make_shard(atlas,n,n+1,src,manifest)
    check_partition(atlas,[manifest],n,n+1,dst)
    print(n,keys(atlas,n,n+1),flush=True)
