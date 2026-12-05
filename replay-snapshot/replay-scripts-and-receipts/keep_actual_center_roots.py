from pathlib import Path
import fcntl,gzip,hashlib,json,re,subprocess
from continue_proofs_dec03 import w,t,done
assert done('pilot-actual-centers')
p=t/'group00-geometry-qa';saved=t/'group00-center-qa-source'
kit=Path('pursuits/mub6/formalization/joint')
agg=Path('MUB6Joint/Mixed/Group00Centers.lean');folder=Path('QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasBatch')
note=Path('pursuits/mub6/notes/fourier-group00-center-roots.json');hand=Path('pursuits/mub6/HANDOVER.md')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
inventory=json.load(gzip.open(w/'pursuits/mub6/notes/phase-atlas-all-center-lean-inputs.json.gz'))
assert inventory['bundle_sha256']==sha(t/'group00-actual-center-archive.jsonl.gz')
rows=json.loads((t/'group00-center-original-inputs.json').read_bytes());files={kit/agg:(saved/agg).read_bytes()}
assert (p/agg).read_bytes()==files[kit/agg]
obj=p/'.lake/build/lib/lean'/agg.with_suffix('.olean');trace=json.loads(obj.with_suffix('.trace').read_bytes());assert not trace['synthetic']
imports=json.loads((p/'.lake/build/ir'/agg.with_suffix('.setup.json')).read_bytes())['importArts']
logs='\n'.join(x['message'] for x in trace['log']);rec={}
for n in (2346,2569,2598,2634):
    d=rows[str(n)];short='Record'+str(n);rel=folder/(short+'.lean');m='.'.join(rel.with_suffix('').parts)
    f=p/rel;assert inventory['records'][n]==[n,f.stat().st_size,sha(f)] and sha(f)==d['source_sha256']
    assert f.read_bytes()==(saved/rel).read_bytes();files[rel]=f.read_bytes()
    obj1=p/'.lake/build/lib/lean'/rel.with_suffix('.olean');tr=json.loads(obj1.with_suffix('.trace').read_bytes())
    assert not tr['synthetic'] and any(k==str(f.resolve()) for k,v in tr['inputs'])
    paths=[p/x for arr in imports[m] for x in arr if x.endswith('.olean')];assert len(paths)==1 and sha(obj1)==sha(paths[0])
    audits={}
    for name in d['declarations']:
        v=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]",logs);assert v
        ax=[a.strip() for a in v[1].split(',')];assert set(ax)<={'propext','Classical.choice','Quot.sound'};audits[name]=ax
    rec[str(n)]={'record_sha256':d['source_record_sha256'],'source':rel.as_posix(),'source_sha256':sha(f),
                  'imported_olean_sha256':sha(paths[0]),'orientation':d['source_orientation'],'axioms':audits}
data={'upstream':inventory['upstream_commit'],'atlas_sha256':inventory['original_atlas_sha256'],
      'center_bundle_sha256':inventory['bundle_sha256'],'toolchain':(p/'lean-toolchain').read_text().strip(),
      'scope':'Unique oriented roots in the two released closed center balls for each of four seeds.',
      'audit_module':'MUB6Joint.Mixed.Group00Centers','audit_source_sha256':sha(p/agg),
      'audit_object_sha256':sha(obj),'records':rec}
files[note]=(json.dumps(data,indent=2)+'\n').encode()
with (t/'local-delivery.lock').open('a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    for rel,b in files.items():
        f=w/rel;f.parent.mkdir(parents=True,exist_ok=True)
        if f.exists():assert f.read_bytes()==b
        else:f.write_bytes(b)
    para='在四个 Fourier 原种子的中心，八个 `oriented_root` 定理已通过 Lean 4.35。每一侧在本侧发布的闭球内有唯一满足原方程、行列式非零且定向正确的根。水平侧签名的虚部为正，垂直侧为负。中心结论与整球 C1 分别核验。[四个原始中心和八项公理审计](notes/fourier-group00-center-roots.json)\n\n'
    h=(w/hand).read_text();marker='## 上一轮交接时的结果';assert h.count(marker)==1
    if para not in h:(w/hand).write_text(h.replace(marker,para+marker))
    ps=list(map(str,[*files,hand]))
    for args in (['add','--',*ps],['diff','--cached','--check','--',*ps],
                 ['commit','--only','-qm','mub6: bind both unique oriented center roots to all four original Fourier seeds','--',*ps]):
        subprocess.run(['git',*args],cwd=w,check=True)
print('Bound the four center modules and their eight native oriented-root proofs to the fixed input inventory.')
