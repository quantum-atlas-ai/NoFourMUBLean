"""Read back SHA-256s alongside Lake's compiler-recorded input and output hashes."""
import hashlib,json,re,sys
from pathlib import Path
q,w,t=map(Path,sys.argv[1:4])
projects=[(q/'.lake/mub6-joint/work/package',Path('MUB6Joint/Seed0Native'),'Slab*.olean'),(w/'.lake/mub6-joint/work/package',Path('MUB6Joint/Seed0Native'),'Slab*.olean'),(w/'.lake/mub6-upstream',Path('KernelAtlas/X/SC175/Subslabs'),'Cell*.olean'),(t/'packed-qa',Path('KernelAtlas/X/SC175/HintData'),'Cell00_03.olean')]
rows={};lines=[]
for project,rel,glob in projects:
 for obj in sorted((project/'.lake/build/lib/lean'/rel).glob(glob)):
    trace=obj.with_suffix('.trace')
    if not trace.is_file():continue
    data=json.loads(trace.read_bytes())
    if data['synthetic']:continue
    module='.'.join((*rel.parts,obj.stem));src=project/rel/obj.with_suffix('.lean').name
    if project.name=='mub6-upstream':src=project/'kernel_atlas/lean'/rel/src.name
    if not src.is_file():continue
    if rel.name=='Seed0Native':
        ns='MUB6Joint.Seed0Native.'+obj.stem+'.checked'
        if src.read_bytes() not in [(t/d/src.name).read_bytes() for d in ['seed0-short','seed0-reviewed']]:continue
    elif rel.name=='Subslabs':
        a,b=map(int,obj.stem[4:].split('_'));ns=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}'
    else:ns='NoFourMUBs.KernelAtlas.X.SC175.Replay00_03.original'
    audited=[re.search("'"+re.escape(ns)+r"' depends on axioms: \[([^\]]*)\]",x['message']) for x in data['log']]
    audited=next((m for m in audited if m),None)
    if audited is None:continue
    axioms=audited[1].split(', ') if audited[1] else []
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'},ns
    texts=[b for a,b in data['inputs'] if str(a).endswith('/'+str(rel/src.name)) and isinstance(b,str)]
    assert len(texts)==1 and len(data['outputs']['o'])==1
    binary=data['outputs']['o'][0].split('.')[0];source=texts[0]
    lines.extend([f'source\t{source}\t{src}',f'object\t{binary}\t{obj}'])
    entry={'module':module,'theorem':ns,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'olean_sha256':hashlib.sha256(obj.read_bytes()).hexdigest(),'lake_input':source,'lake_output':binary,'axioms':axioms}
    if module in rows:assert rows[module]['source_sha256']==entry['source_sha256']
    rows[module]=entry
dest=t/'trace-readback-1814'
dest.with_suffix('.tsv').write_text('\n'.join(lines)+'\n')
dest.with_suffix('.json').write_text(json.dumps(list(rows.values()),indent=2)+'\n')
print(len(rows),'unique audited declarations,',len(lines),'hashes for independent Lake readback')
