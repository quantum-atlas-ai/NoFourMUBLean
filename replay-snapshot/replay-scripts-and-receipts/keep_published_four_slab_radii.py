from continue_proofs_dec03 import t,w,done
from pathlib import Path
import fcntl,hashlib,json,re,subprocess,sys,time
while not done('four-original-sc175-at-published-radii'):time.sleep(20)
p=w/'.lake/mub6-upstream';lib=Path('pursuits/mub6/sources/no-four-mubs')
ray=Path('kernel_atlas/lean/KernelAtlas/X/SC175');ns='KernelAtlas.X.SC175.'
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
note=Path('pursuits/mub6/notes/sc175-four-continuous-slabs.json');hand=Path('pursuits/mub6/HANDOVER.md')
mod=ns+'PilotSlabBars';path=Path(*mod.split('.'));src=p/ray/'PilotSlabBars.lean'
obj=p/'.lake/build/lib/lean'/path.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes())
fqn='NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs.covered_at_bars'
assert not tr['synthetic'] and any(k==str(src.resolve()) for k,v in tr['inputs'])
assert src.read_bytes()==(t/'native-pilot-slab-geometry-sources/PilotSlabBars.lean').read_bytes()
msgs='\n'.join(v['message'] for v in tr['log']);m=re.search("'"+re.escape(fqn)+r"' depends on axioms: \[([^\]]+)\]",msgs);axs=[x.strip() for x in m[1].split(',')];assert set(axs)=={'propext','Classical.choice','Quot.sound'}
setup=json.loads((p/'.lake/build/ir'/path.with_suffix('.setup.json')).read_bytes())['importArts'];inputs={}
for n in ('SigmaData','SigmaOperator','PilotSlabs'):
    f=p/ray/(n+'.lean');ob=p/'.lake/build/lib/lean'/Path(*(ns+n).split('.')).with_suffix('.olean')
    files=[p/x for g in setup[ns+n] for x in g if x.endswith('.olean')]
    assert len(files)==1 and sha(files[0])==sha(ob) and not json.loads(ob.with_suffix('.trace').read_bytes())['synthetic']
    inputs[n]={'source_sha256':sha(f),'imported_olean_sha256':sha(ob)}
with (t/'local-delivery.lock').open('a') as guard:
    fcntl.flock(guard,fcntl.LOCK_EX)
    d=json.loads((w/note).read_bytes());assert d['olean_sha256']==inputs['PilotSlabs']['imported_olean_sha256']
    f=lib/'sc175/PilotSlabBars.lean';g=lib/'materialize.py'
    (w/f).write_bytes(src.read_bytes())
    gen=lib/'split_sc175_sigma.py'
    (w/gen).write_bytes((t/'split_sc175_sigma.py').read_bytes())
    s=(w/g).read_text();line='                shutil.copy2(HERE / "sc175/PilotSlabs.lean", root / "kernel_atlas/lean/KernelAtlas/X/SC175")'
    repl='                for source in ("PilotSlabs.lean", "PilotSlabBars.lean"):\n                    shutil.copy2(HERE / "sc175" / source, root / "kernel_atlas/lean/KernelAtlas/X/SC175")'
    repl+='\n                split_sigma(root / "kernel_atlas/lean/KernelAtlas/X/SC175")'
    if line in s:
        s=s.replace('from tempfile import TemporaryDirectory\n','from tempfile import TemporaryDirectory\n\nfrom split_sc175_sigma import split as split_sigma\n')
        (w/g).write_text(s.replace(line,repl))
    else:assert repl in s
    fresh=t/'four-original-bars-source-reproduction'
    if not fresh.exists():subprocess.run([sys.executable,'-B',w/g,'--joint','--split-sc175',fresh],cwd=w,check=True)
    for n in ['Sigma','SigmaData','SigmaOperator','SigmaCell','SigmaRows/Row00','SigmaRows/Row55','PilotSlabs','PilotSlabBars']:assert (fresh/ray/(n+'.lean')).read_bytes()==(p/ray/(n+'.lean')).read_bytes()
    d['at_published_radii']={'module':mod,'theorem':fqn,'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':axs,
        'inputs':inputs,'remaining_hypotheses':['phase vector lies in the indicated one of four root windows and is normalized in the unit cube'],
        'source_operator_bound':'NoFourMUBs.KernelAtlas.X.SC175.e0OK_', 'operator_module':'KernelAtlas.X.SC175.SigmaOperator', 'full_sigma_dominance_required_here':False,'radii':['tq2.rHbar','tq2.nbar','pq.rbar','pq.rFbar']}
    (w/note).write_text(json.dumps(d,indent=2)+'\n')
    para='原版 SC175 的四个连续相位分片已用源记录的四项半径和算子界封闭。定理 `covered_at_bars` 只要求输入相位在对应子区内并满足相位归一化。[几何回执](notes/sc175-four-continuous-slabs.json)\n\n'
    h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
    if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
    ps=list(map(str,[f,g,gen,note,hand]))
    for args in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: discharge operator and radius premises on four native SC175 windows','--',*ps]):
        subprocess.run(['git',*args],check=True,cwd=w)
