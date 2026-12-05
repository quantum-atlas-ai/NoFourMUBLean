import sys,subprocess,json,fcntl
from pathlib import Path
from continue_proofs_dec03 import t,w
base=Path('pursuits/mub6');scripts=base/'experiments';lib=base/'sources/no-four-mubs'
v=scripts/'check_sc175_sigma.py';g=lib/'split_sc175_sigma.py';note=base/'notes/sc175-sigma-exact-margins.json';hand=base/'HANDOVER.md'
sys.path.insert(0,str(w/scripts))
from check_sc175_sigma import check
from split_sc175_sigma import proofs
original=t/'four-source-checkout-for-continuous-slab/kernel_atlas/lean/KernelAtlas/X/SC175'
res=check(t.parent/'mub6-intake-20261201/no-four')
prior=json.loads((t/'independent-sc175-sigma-margins.json').read_bytes());assert res['row_column_margins']==prior['row_column_margins'] and res['operator_square_slack']==prior['operator_square_slack']
allfiles=proofs(original)
assert len(allfiles)==40
for n,body in allfiles.items():
 f=Path(*n.split('.')).with_suffix('.lean');assert body==(t/'native-operator-sigma-split'/f).read_text()
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 (w/v).write_bytes((t/v.name).read_bytes());(w/g).write_bytes((t/g.name).read_bytes())
 (w/note).write_text(json.dumps(res,indent=2)+'\n')
 h=(w/hand).read_text();mark='## 上一轮交接时的结果'
 para='SC175 原表的 `sigmaOK_\u0060 在 Lean 4.35 的单次归约中停于 Taylor 网格。用固定源码逐项做精确有理数复算，36 个 Taylor 条目、算子误差标量和 36 行的行列对角占优不等式均成立。拆分器保留原表与阈值，为 36 个坐标生成独立 Lean 目标。完整奇异值定理以拆分后的内核回执为准。[有理数回执](notes/sc175-sigma-exact-margins.json) · [分片生成器](sources/no-four-mubs/split_sc175_sigma.py)\n\n'
 assert h.count(mark)==1
 if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
 ps=list(map(str,[v,g,note,hand]))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: isolate the 36 original SC175 singular-value checks and verify their rational margins','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
