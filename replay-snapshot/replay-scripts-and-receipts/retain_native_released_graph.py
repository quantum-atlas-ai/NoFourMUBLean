from continue_proofs_dec03 import t,w,done
from pathlib import Path
import json,hashlib,fcntl,subprocess,re,time
while not done('sc175-released-408-graph'):time.sleep(15)
p=t/'sc175-native-shared-geometry';root='KernelAtlas.X.SC175.ColorCertificate.';ns='NoFourMUBs.'+root
m=root+'Released';f=Path(*m.split('.'));src=p/'kernel_atlas/lean'/f.with_suffix('.lean')
obj=p/'.lake/build/lib/lean'/f.with_suffix('.olean')
get=lambda p:json.loads(p.read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
trace=get(obj.with_suffix('.trace'));assert not trace['synthetic'] and any(k==str(src.resolve()) for k,v in trace['inputs'])
msg='\n'.join(x['message'] for x in trace['log'])
axs=[a.strip() for a in re.search("'"+re.escape(ns+'noTwoReleased')+r"' depends on axioms: \[([^\]]+)\]",msg,re.S)[1].split(',')]
assert set(axs)<={'propext','Classical.choice','Quot.sound'}
setup=get(p/'.lake/build/ir'/f.with_suffix('.setup.json'))['importArts']
deps={}
for n in ['KernelAtlas.SC175Replay.Data','NoFourMUBs.StageC.Assembly',root+'Six',root+'SourceRows','KernelAtlas.X.SC175.RowValues']:
 targets=[p/x for group in setup[n] for x in group if x.endswith('.olean')];assert len(targets)==1
 deps[n]=sha(targets[0])
regular=t/'ColorReleased.lean';old='import KernelAtlas.X.SC175.Rows2\n';real='import KernelAtlas.SC175Replay.Data\n'
assert src.read_text()==regular.read_text().replace(old,real)
up=t.parent/'mub6-intake-20261201/no-four';rel='kernel_atlas/lean/KernelAtlas/X/SC175/Rows2.lean'
original=subprocess.check_output(['git','-C',up,'show','827b48379bf52fc0272654afe54f682f7eb77036:'+rel])
rowdata=p/'kernel_atlas/lean/KernelAtlas/X/SC175/RowValues.lean'
start=b'set_option maxRecDepth 100000\n';tail=original[original.index(start):]
assert rowdata.read_bytes().endswith(tail) and tail.count(b'noncomputable def ')==818
base=Path('pursuits/mub6');record=base/'notes/sc175-released-graph.json';hand=base/'HANDOVER.md';adapter=base/'sources/no-four-mubs/sc175/window-geometry/Released.lean'
out=dict(upstream='827b48379bf52fc0272654afe54f682f7eb77036',theorem=ns+'noTwoReleased',axioms=axs,source_sha256=sha(src),olean_sha256=sha(obj),rows_source_sha256=hashlib.sha256(original).hexdigest(),row_values_reproduced=818,imports=deps,physical_edge_bounds='separate continuous proof obligations',label_count=408)
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 assert not (w/record).exists()
 (w/record).write_text(json.dumps(out,indent=2)+'\n');(w/adapter).write_bytes(src.read_bytes())
 h=(w/hand).read_text();mark='## 上一轮交接时的结果'
 para='SC175 六轮消除证明已经接上原几何工程的 408 个标签。\x60noTwoReleased\x60 对发布的正交和互无偏两张位表直接给出 \x60NoTwoCliques\x60；818 个行表声明与固定源码逐字相同。将连续向量的内积条件转移到这两张位表仍需物理边界。[图定理与内核回执](notes/sc175-released-graph.json)\n\n'
 assert h.count(mark)==1;(w/hand).write_text(h.replace(mark,para+mark))
 paths=list(map(str,[adapter,record,hand]))
 for c in (['add','--',*paths],['diff','--cached','--check','--',*paths],['commit','--only','-qm','mub6: attach the checked six-round obstruction to the 408 original geometric labels','--',*paths]):subprocess.run(['git',*c],cwd=w,check=True)
