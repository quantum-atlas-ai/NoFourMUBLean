import fcntl,hashlib,json,gzip,re,sys,shutil,subprocess
from pathlib import Path
w,t=map(Path,sys.argv[1:3]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from assemble_phase_atlas_polar import inspect
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
notes=w/'pursuits/mub6/notes';p=t/'group00-geometry-qa';rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch')
tool=p/'lean-toolchain';frozen=notes/'phase-atlas-polar-lean-inputs.json.gz';inv=json.load(gzip.open(frozen));previous=json.loads((notes/'phase-atlas-polar-resume.json').read_bytes())
pr={f'Seed{i:04d}' for i in previous['local_indices']}
for f in sorted((notes/'phase-atlas-polar-kernel').glob('*.json.gz')):pr.update(json.load(gzip.open(f))['records'])
assert len(pr)==previous['unique_spheres']==854
log=(t/'pilot-c1-and-caps.log').read_text()
audit=['propext','Classical.choice','Quot.sound'];seeds={}
for i,n,tag,mod in json.loads((t/'group00-source-caps/charts.json').read_bytes()):
    src=p/rel/tag;dst=w/rel/tag;obj=p/'.lake/build/lib/lean'/rel/tag
    scope='QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.'+tag+'.sphereCovered'
    found=re.findall("'"+re.escape(scope)+r"' depends on axioms: \[([^\]]+)\]",log);assert len(found)==1 and [x.strip() for x in found[0].split(',')]==audit
    assert 'Built '+mod+' (' in log and inspect(src)==inv['records'][tag] and tag not in pr
    for f in src.glob('*.lean'):
        dest=dst/f.name;dest.parent.mkdir(parents=True,exist_ok=True)
        assert (obj/(f.stem+'.olean')).is_file()
        if dest.exists():assert dest.read_bytes()==f.read_bytes()
        else:shutil.copy2(f,dest)
    assert inspect(dst)==inspect(src)
    seeds[tag]=dict(seed=i,caps=n,module=mod,theorem=scope,axioms=audit,source_inventory=inspect(src),result_source_sha256=sha(src/'Result.lean'),result_object_sha256=sha(obj/'Result.olean'))
assert len(seeds)==4 and sum(s['caps'] for s in seeds.values())==180
receipt=notes/'fourier-group00-boundary-spheres.json'
record=dict(atlas_sha256=inv['atlas_sha256'],toolchain=tool.read_text().strip(),mathlib_revision=subprocess.check_output(['git','-C',p/'.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip(),published_inventory_sha256=sha(frozen),records=seeds,previously_checked_spheres=len(pr),distinct_checked_spheres=len(pr.union(seeds)),released_spheres=2776)
receipt.write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n')
with (t/'local-delivery.lock').open('w') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    h=w/'pursuits/mub6/HANDOVER.md';s=h.read_text();title='四个 Fourier 种子的 180 个原球冠';idx=s.index('## 上一轮交接时的结果')
    if title not in s:h.write_text(s[:idx]+title+'已经通过 Lean 的球面方向覆盖检查。种子 2346、2569、2598、2634 分别有 58、55、22、45 个球冠，其 `sphereCovered` 对任意正半径成立。四个定理都只用标准三公理，全部源码符合冻结清单。去重后的球面覆盖为 858/2,776。各球冠命中后转入邻球内部的证明仍需另外接合。[四球回执](notes/fourier-group00-boundary-spheres.json)\n\n'+s[idx:])
    paths=[str(h.relative_to(w)),str(receipt.relative_to(w)),*(str((rel/tag)) for tag in seeds),'pursuits/mub6/routes/fourier-seed-enclosures.md']
    subprocess.run(['git','add','--',*paths],cwd=w,check=True)
    subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True)
    subprocess.run(['git','commit','--only','-m','mub6: certify all four original Fourier-pilot boundary spheres covering 180 caps','--',*paths],cwd=w,check=True,stdout=subprocess.DEVNULL)
print('Accepted original spheres, distinct total',record['distinct_checked_spheres'])
