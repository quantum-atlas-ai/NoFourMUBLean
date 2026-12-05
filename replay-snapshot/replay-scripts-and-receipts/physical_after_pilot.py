"""Adopt the tested physical proof layout for other cells only after the original complete pilot passes."""
import hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
t,w=map(Path,sys.argv[1:3]);base=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
records=json.loads((t/'sc175-concat-fingerprints.json').read_bytes())
out=t/'sc175-physical-segments';prior=t/'sc175-concat/KernelAtlas/X/SC175'
with (t/'physical-segments-generated.log').open('w') as f:
    subprocess.run([sys.executable,'-B',str(t/'physical_sc_parts.py'),str(prior),str(t/'sc175-partitions'),str(out),*sorted(records)],check=True,stdout=f)
for path,expected in json.loads((t/'sc175-physical-segments-cell03-hashes.json').read_bytes()).items():
    assert hashlib.sha256((out/path).read_bytes()).hexdigest()==expected
status=t/'sc175-segmented-cell03.exit'
while not status.exists():time.sleep(3)
if int(status.read_bytes())!=0:sys.exit('The physical pilot needs repair')
obj=w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs/Cell00_03.olean'
assert obj.stat().st_size and not json.loads(obj.with_suffix('.trace').read_bytes())['synthetic']
log=(t/'sc175-segmented-cell03.log').read_text()
assert "sub2_0_3' depends on axioms:" in log and 'Build completed successfully' in log and 'sorryAx' not in '\n'.join(s for s in log.splitlines() if 'sub2_0_3' in s)
for key in (t.glob('sc175-certified-cells-*.log')):
    assert key.stem.removeprefix('sc175-certified-cells-') not in records, 'A dense build has started'
for cell,(data,proof) in records.items():
    if cell=='Cell00_03':continue
    dest=base/'Subslabs'/(cell+'.lean')
    assert hashlib.sha256(dest.read_bytes()).hexdigest()==proof
    candidate=out/'Subslabs'/dest.name; original=dest.read_text();after=candidate.read_text();mark='/-- Every original top-level bin accepts'
    assert original[original.index(mark):]==after[after.index(mark):]
    shutil.copytree(out/'PhysicalParts'/cell,base/'PhysicalParts'/cell,dirs_exist_ok=True)
    staged=dest.with_suffix('.staged')
    shutil.copy2(candidate,staged);os.replace(staged,dest)
print('Successfully checked the dense physical pilot and staged',len(records)-1,'certificate-preserving continuations.',flush=True)
