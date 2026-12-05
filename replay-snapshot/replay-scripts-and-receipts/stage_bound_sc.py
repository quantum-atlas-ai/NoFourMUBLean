"""Stage the fixed-size decoder proofs and preserve every previously accepted original SC175 cell."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys

w,t=map(Path,sys.argv[1:3])
g=w/'pursuits/mub6/experiments/export_seed0_native_hints.py'
base=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
original=t/'fresh-sc175/kernel_atlas/lean/KernelAtlas/X/SC175/Subslabs'
objects=w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs'
proof=t/'sc175-short/KernelAtlas/X/SC175'
accepted={o.stem for o in objects.glob('Cell*.olean') if o.stat().st_size and not json.loads(o.with_suffix('.trace').read_bytes())['synthetic']}
select=[]
for f in sorted((t/'sc175-partitions').glob('Cell*.json')):
    d=json.loads(f.read_bytes())
    if len(d['words'])>4000 and f.stem not in accepted:select.append(f.stem)
assert 'Cell00_03' in select and len(accepted)>=4
args=[sys.executable,'-B',str(t/'bounded_sc_sources.py'),str(g),str(t/'sc175-partitions'),str(original),str(t/'sc175-short'),*select]
ret=subprocess.run(args,cwd=t,stdout=(t/'sc175-short-release.log').open('w'))
ret.check_returncode()
shutil.copy2(t/'packed-qa/KernelAtlas/X/SC175/PackedSteps.lean',base/'PackedSteps.lean')
(base/'HintData').mkdir(exist_ok=True)
meta={}
for name in select:
    pure=proof/'HintData'/(name+'.lean')
    dest=base/'HintData'/pure.name
    if dest.exists(): assert dest.read_bytes()==pure.read_bytes(),dest
    else: shutil.copy2(pure,dest)
    src=proof/'Subslabs'/pure.name
    dest=base/'Subslabs'/pure.name
    prev=(t/'sc175-scoped/Subslabs'/pure.name)
    assert dest.read_bytes() in (src.read_bytes(),(original/pure.name).read_bytes(),prev.read_bytes()),dest
    if dest.read_bytes()!=src.read_bytes():shutil.copy2(src,dest)
    meta[name]=[hashlib.sha256(f.read_bytes()).hexdigest() for f in (pure,src)]
(t/'sc175-short-fingerprints.json').write_text(json.dumps(meta,indent=2)+'\n')
print('Kept',len(accepted),'kernel-checked cells; bounded replay for',len(select),'source cells',flush=True)
