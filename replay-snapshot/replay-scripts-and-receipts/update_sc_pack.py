from pathlib import Path
import json,hashlib,shutil,subprocess,sys,time
w,t=map(Path,sys.argv[1:3])
g=w/'pursuits/mub6/experiments/export_seed0_native_hints.py'
orig=t/'fresh-sc175/kernel_atlas/lean/KernelAtlas/X/SC175/Subslabs'
oldroot=t/'sc175-short/KernelAtlas/X/SC175'
newroot=t/'sc175-concat/KernelAtlas/X/SC175'
actual=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
manifest=json.loads((t/'sc175-short-fingerprints.json').read_bytes())
with (t/'sc175-concat-release.log').open('w') as log:
 subprocess.run([sys.executable,'-B',str(t/'bounded_sc_sources.py'),str(g),str(t/'sc175-partitions'),str(orig),str(t/'sc175-concat'),*sorted(manifest)],check=True,stdout=log)
pilot=t/'sc175-bounded-cell03.log'
if pilot.exists() and not (t/'sc175-bounded-cell03.exit').exists():
    raise RuntimeError('retry the staged update once the in-flight pilot exits')
helper=actual/'PackedSteps.lean'
assert helper.read_bytes() in [(t/'PackedSteps-v1.lean').read_bytes(),(t/'packed-qa/KernelAtlas/X/SC175/PackedSteps.lean').read_bytes()]
shutil.copy2(t/'packed-qa/KernelAtlas/X/SC175/PackedSteps.lean',helper)
for cell,digests in manifest.items():
    p=Path('HintData')/(cell+'.lean')
    old=(oldroot/p).read_bytes();new=(newroot/p).read_bytes()
    assert (actual/p).read_bytes() in [old,new]
    assert hashlib.sha256(old).hexdigest()==digests[0]
    assert (oldroot/'Subslabs'/p.name).read_bytes()==(newroot/'Subslabs'/p.name).read_bytes()
    if (actual/p).read_bytes()!=new:shutil.copy2(newroot/p,actual/p)
    digests[0]=hashlib.sha256(new).hexdigest()
(t/'sc175-concat-fingerprints.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('Installed',len(manifest),'bounded packed identities, with unchanged physical check bodies')
