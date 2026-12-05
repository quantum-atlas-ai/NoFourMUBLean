import gzip,hashlib,io,json,re,tarfile
from pathlib import Path, PurePosixPath
D=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203');V=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202');J=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202/.lake/mub6-joint/work/package');L=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202')
rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
proot=D/'pursuits/mub6'; arc=proot/'formalization/20261203-handover.tar.gz'; entries={}
def add(path,data):
    name=PurePosixPath(path).as_posix()
    assert not name.startswith('/') and '..' not in PurePosixPath(name).parts and name not in entries
    b=data if isinstance(data,bytes) else Path(data).read_bytes()
    assert b'/home/agony/' not in b and b'/home/timidly/' not in b
    entries[name]=b
def select_tree(prefix,root):
    for f in sorted(root.rglob('*.lean')):add(prefix+'/'+f.relative_to(root).as_posix(),f)
for mod in ['FourierJacobianForm','FourierSeedReuse','SeedAtlasLaurentTable','SeedAtlasSourceFourierBound']:
    add('oq/'+str(rel/(mod+'.lean')), V/rel/(mod+'.lean'))
for sub,num in [('SeedAtlasLaurentStages',35),('FourierSeedEnclosures',26)]:
    path=V/rel/sub;assert len(list(path.glob('*.lean')))==num
    select_tree('oq/'+str(rel/sub),path)
for name in ['FourierEnclosure','FourierEnclosureGeometry','FourierJacobian','FourierMatched','FourierPhaseGrid','FourierTableChecks','FirstPolarTransfer','PolarTransfers','TaoColumns','TaoRecordFree','CertifiedFirstSeed','HintSeedData','Seed0TerminalCatalog']:
    add('joint/MUB6Joint/'+name+'.lean',J/'MUB6Joint'/(name+'.lean'))
for sub in ['FourierPilot','Mixed']:
    select_tree('joint/MUB6Joint/'+sub,J/'MUB6Joint'/sub)
for name in ['emit_strict_modes_staged','emit_strict_modes_modules','emit_fourier_source_pilot','emit_fourier_enclosure_lean','stage_mixed_atlas','export_seed0_native_hints_recursive','stage_local_graph','local_graph_receipt','stage_tao_local','local_tao_receipt']:
    file=L/(name+'.py')
    if name=='local_graph_receipt':
        parts=file.read_text().splitlines()
        assert parts[2].startswith('logroot=Path') and 'idx=int(sys.argv[1])' in parts[2]
        parts[2]="logroot,qa,delivery=map(Path,sys.argv[1:4]); idx=int(sys.argv[4]);code=f'{idx:03}'"
        add('generators/'+name+'.py', ('\n'.join(parts)+'\n').encode())
    else:add('generators/'+name+'.py',file)
add('oq/pursuits/mub6/sources/no-four-mubs/materialize.py',L/'joint-materializer-check/materialize.py')
changed=json.loads((L/'recursive-affected.json').read_bytes())
assert changed['words']==326422 and len(changed['changed'])==33
assert len(list((L/'joined-recursive').glob('Slab*.lean')))==144
for p in (L/'joined-recursive').glob('*.lean'):add('joint/MUB6Joint/Seed0Native/'+p.name,p)
add('joint/MUB6Joint/Seed0Native/RecursiveBin.lean',J/'MUB6Joint/Seed0Native/RecursiveBin.lean')
add('receipts/recursive-stream.json',L/'recursive-affected.json')
add('receipts/stream-counts.json',L/'joined-recursive.json')
buildlog=(L/'first-seed-whole-fixed.log').read_text()
proofs=[]
for name in sorted(set(re.findall(r'(?:Built|Replayed) MUB6Joint\.Seed0Native\.(Slab\d\d_\d\d)',buildlog))):
    old=(L/'joined-fixed'/(name+'.lean')).read_bytes()
    obj=J/'.lake/build/lib/lean/MUB6Joint/Seed0Native'/(name+'.olean')
    assert obj.is_file() and not json.loads(obj.with_suffix('.trace').read_text()).get('synthetic')
    assert re.search(re.escape(f"MUB6Joint.Seed0Native.{name}.checked' depends on axioms: ")+r'\[propext, Classical.choice, Quot.sound\]',buildlog),name
    same=old==entries['joint/MUB6Joint/Seed0Native/'+name+'.lean']
    if not same:add('prior-checked/MUB6Joint/Seed0Native/'+name+'.lean',old)
    proofs.append(dict(module='MUB6Joint.Seed0Native.'+name,source_sha256=hashlib.sha256(old).hexdigest(),olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest(),same_as_overlay=same))
assert len(proofs)==10
add('receipts/seed0-slab-proofs.json',(json.dumps(proofs,indent=2)+'\n').encode())
# The full ordered stages and witnesses are saved directly so restoration needs no old logs.
hashes={n:hashlib.sha256(b).hexdigest() for n,b in sorted(entries.items())}
add('MANIFEST.json',(json.dumps(hashes,indent=2,sort_keys=True)+'\n').encode())
with arc.open('wb') as out,gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0) as z,tarfile.open(fileobj=z,mode='w',format=tarfile.USTAR_FORMAT) as tar:
    for name,b in sorted(entries.items()):
        t=tarfile.TarInfo(name);t.size=len(b);t.mtime=0;t.mode=0o644;tar.addfile(t,io.BytesIO(b))
with tarfile.open(arc,'r:gz') as tar:
    manifest=json.load(tar.extractfile('MANIFEST.json'));assert manifest==hashes
    assert set(tar.getnames())==set(manifest)|{'MANIFEST.json'}
    for n,h in manifest.items():
        assert tar.getmember(n).isfile() and hashlib.sha256(tar.extractfile(n).read()).hexdigest()==h
print(len(entries),arc.stat().st_size,hashlib.sha256(arc.read_bytes()).hexdigest())
