import hashlib,json,sys,fcntl,subprocess
from pathlib import Path
from fractions import Fraction
from continue_proofs_dec03 import w,t
base=Path('pursuits/mub6');gen=base/'experiments/export_fourier_normal_fits.py';note=base/'notes/fourier-normal-fits.json';hand=base/'HANDOVER.md'
sys.path.insert(1,str(w/base/'experiments'))
from export_fourier_normal_fits import release_fits
notes=release_fits()
out=t/'fourier-tube-original-normal-data'
earlier=json.loads((out/'exact-normal-budgets.json').read_bytes())
assert len(notes)==97 and all(all(a[k]==v for k,v in b.items()) for a,b in zip(notes,earlier,strict=True))
assert [r['seed'] for r in notes[:4]]==[2346,2569,2598,2634]
data={'upstream':'827b48379bf52fc0272654afe54f682f7eb77036','atlas_sha256':'33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf',
'method':'Exact rational checks at both published pi endpoints in the original Fourier frame. Center and four directional residuals use outward bounds. The total adds the full source normal budget and absolute-coordinate tangent contributions.',
'kernel_status':'The rational computation here is independent of the Lean replay. Kernel receipts are recorded separately as available.',
'fourier_normal_limit':'1/50','fits_sha256':hashlib.sha256((json.dumps(notes,indent=2)+'\n').encode()).hexdigest(),
'group00':[r for r in notes[:4]],'count':97,'largest':max(earlier,key=lambda v:Fraction(v['whole_bound']))}
with (t/'local-delivery.lock').open('a') as l:
 fcntl.flock(l,fcntl.LOCK_EX)
 (w/gen).write_bytes((t/gen.name).read_bytes());(w/note).write_text(json.dumps(data,indent=2)+'\n')
 s=(w/hand).read_text();mark='## 上一轮交接时的结果'
 para='四个原种子的仿射框架还可直接投影到 SC175 的 Fourier 切空间。精确有理数复算包含两个 π 端点、四个切向和原法向预算，所得四个整球法向误差上界分别小于 0.01255、0.01476、0.01318、0.01407 弧度。97 行的最大值小于 0.01587，均低于 1/50。这是直接从原数据得到的有理数检验，整球排除另需 Lean 几何与 SC175 证书。[四个拟合、全表摘要与重放口径](notes/fourier-normal-fits.json) · [精确重建](experiments/export_fourier_normal_fits.py)\n\n'
 assert mark in s
 if para not in s:(w/hand).write_text(s.replace(mark,para+mark))
 ps=list(map(str,[gen,note,hand]))
 for cmd in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: bound the original 97 Fourier normal displacements by exact rational projections','--',*ps]):subprocess.run(['git',*cmd],cwd=w,check=True)
