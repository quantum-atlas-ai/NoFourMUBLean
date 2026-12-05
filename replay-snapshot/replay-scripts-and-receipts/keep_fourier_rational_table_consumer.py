from continue_proofs_dec03 import t,w,strict,done
from pathlib import Path
import fcntl,hashlib,json,re,subprocess
assert done('strict-table-rational-consumer-v3')
proj=strict/'.lake/mub6-joint/work/package'
rel=Path('MUB6Joint/FourierTableChecks.lean');out=Path('pursuits/mub6/formalization/joint')/rel
receipt=Path('pursuits/mub6/notes/fourier-rational-strictness.json');hand=Path('pursuits/mub6/HANDOVER.md')
obj=proj/'.lake/build/lib/lean'/rel.with_suffix('.olean');src=proj/rel;sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(src.resolve()) for k,v in tr['inputs'])
assert src.read_bytes()==(t/'strict-repaired-sources'/rel.name).read_bytes()
fqn='MUB6Joint.FourierTableChecks.physical';m=re.search("'"+re.escape(fqn)+r"' depends on axioms: \[([^\]]+)\]",'\n'.join(v['message'] for v in tr['log']))
ax=[v.strip() for v in m[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'}
setup=json.loads((proj/'.lake/build/ir'/rel.with_suffix('.setup.json')).read_bytes())['importArts'];inputs={}
for f in ['MUB6Joint.FourierPhaseGrid','QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceFourierBound','QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentTable']:
    a=Path(*f.split('.')).with_suffix('.lean');js=f.startswith('MUB6Joint.')
    f1=(proj if js else strict)/a;assert (w/('pursuits/mub6/formalization/joint' if js else '')/a).read_bytes()==f1.read_bytes()
    x=[proj/d for ys in setup[f] for d in ys if d.endswith('.olean')];assert len(x)==1
    inputs[f]={'source_sha256':sha(f1),'imported_olean_sha256':sha(x[0])}
row={'pinned_source':'827b48379bf52fc0272654afe54f682f7eb77036','module':'MUB6Joint.FourierTableChecks','theorem':fqn,'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':ax,'input_modules':inputs,'domain':'Closed real unit ball in the four parameters of the specified affine chart.','premises':['Angles bounded by four and exact per-mode rounded phases','Per-mode directional squared norm and nonnegative bound','Exact center sum, four moment bounds and fifth-order tail on the same row'],'individual_seed_checks':[]}
with (t/'local-delivery.lock').open('a') as lk:
    fcntl.flock(lk,fcntl.LOCK_EX)
    (w/out).write_bytes(src.read_bytes());(w/receipt).write_text(json.dumps(row,indent=2)+'\n')
    mark='## 上一轮交接时的结果';s=(w/hand).read_text();para='有理数相位、方向矩和五阶余项已接到真实 Fourier 判别式。定理 `FourierTableChecks.physical` 从同一行的各项精确算术检查，推出整个闭参数球上判别式严格大于 1/2。逐球算术继续按原坐标核验。[定理与前提](notes/fourier-rational-strictness.json)\n\n';assert s.count(mark)==1
    if para not in s:(w/hand).write_text(s.replace(mark,para+mark))
    files=list(map(str,[out,receipt,hand]))
    for cmd in (['add','--',*files],['diff','--cached','--check','--',*files],['commit','--only','-qm','mub6: turn exact Laurent row arithmetic into strictness on the real parameter ball','--',*files]):subprocess.run(['git',*cmd],cwd=w,check=True)
