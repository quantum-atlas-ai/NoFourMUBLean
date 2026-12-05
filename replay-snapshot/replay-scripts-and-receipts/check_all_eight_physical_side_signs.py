from pathlib import Path
import hashlib,fcntl,json,re,subprocess
from continue_proofs_dec03 import t,w,done,build
p=t/'group00-geometry-qa';base=Path('pursuits/mub6');rel=Path('MUB6Joint/SideSigns/Pilot.lean');out=base/'formalization/joint'/rel
summary=base/'notes/fourier-group00-side-bounds.json';hand=base/'HANDOVER.md';s=t/'pilot-signed-physical'/rel
dest=p/rel
if dest.exists():assert s.read_bytes()==dest.read_bytes()
else:dest.write_bytes(s.read_bytes())
assert all(done('source-signs-'+str(i)) for i in (2346,2569,2598,2634))
build('fourier-all-eight-physical-side-signs',p,['MUB6Joint.SideSigns.Pilot'],8)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
obj=p/'.lake/build/lib/lean'/rel.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(dest.resolve()) for k,v in tr['inputs'])
msgs='\n'.join(x['message'] for x in tr['log']);fqn='MUB6Joint.SideSigns.Pilot.signs'
a=re.search("'"+re.escape(fqn)+r"' depends on axioms: \[([^\]]+)\]",msgs);ax=[x.strip() for x in a[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'}
setup=json.loads((p/'.lake/build/ir'/rel.with_suffix('.setup.json')).read_bytes())['importArts']
with (t/'local-delivery.lock').open('a') as guard:
    fcntl.flock(guard,fcntl.LOCK_EX)
    d=json.loads((w/summary).read_bytes());inputs={}
    for seed in (2346,2569,2598,2634):
        for side in ('Right','Lower'):
            name='MUB6Joint.SideSigns.Seed'+str(seed)+side
            objs=[p/x for g in setup[name] for x in g if x.endswith('.olean')]
            assert len(objs)==1 and sha(objs[0])==d['seeds'][str(seed)][side]['olean_sha256']
            inputs[name]=sha(objs[0])
    d['coupled_physical_signs']={'module':'MUB6Joint.SideSigns.Pilot','theorem':fqn,'scope':'Uniform signed 1/20 bound for both dephased complex side signatures in each full four-tangent, nine-normal box.','inputs':inputs,'source_sha256':sha(s),'olean_sha256':sha(obj),'axioms':ax}
    (w/out).write_bytes(s.read_bytes());(w/summary).write_text(json.dumps(d,indent=2)+'\n')
    para='四个原始 Fourier 包络的八个侧向界都已用于复矩阵签名。`Pilot.signs` 在整组四个切向、九个法向坐标的误差盒上，证明水平签名虚部大于 1/20、垂直签名虚部小于 −1/20。[统一定理与八个输入](notes/fourier-group00-side-bounds.json)\n\n'
    h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
    if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
    ps=list(map(str,[out,summary,hand]))
    for cmd in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: apply all eight exact side bounds to the four physical Fourier boxes','--',*ps]):subprocess.run(['git',*cmd],cwd=w,check=True)
