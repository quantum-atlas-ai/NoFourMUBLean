"""Use the same published XC and radius propositions after the sparse physical graph is checked, then run four and all 97."""
from continue_proofs_dec03 import t,w,e,build,script,done
from pathlib import Path
import hashlib,json,time
native=t/'sc175-factored-release'
while not done('physical-sc175-sparse-stageC'):
 if done('factored-global97') or done('fourier97-global'):raise SystemExit(0)
 flag=t/'physical-sc175-sparse-stageC.exit'
 if flag.exists() and flag.read_text().strip()!='0':raise SystemExit('the released sparse edge assembly requires repair')
 time.sleep(30)
base=native/'kernel_atlas/lean/KernelAtlas/X/SC175'
s=(base/'XC.lean').read_text();assert s.count('import KernelAtlas.X.SC175.StageC2')==1 and s.count('=> stageC2 ')==1
s=s.replace('import KernelAtlas.X.SC175.StageC2','import KernelAtlas.X.SC175.SparseStageC').replace('=> stageC2 ','=> stageC2Sparse ')
out=base/'SparseXC.lean'
if out.exists():assert out.read_text()==s
else:out.write_text(s)
folder=native/'lean/NoFourMUBs/X';s=(folder/'Radius0175.lean').read_text();assert s.count('import KernelAtlas.X.SC175.XC')==1
before=s;s=s.replace('import KernelAtlas.X.SC175.XC','import KernelAtlas.X.SC175.SparseXC');out=folder/'Radius0175Sparse.lean'
assert s[s.index('/-!'):]==before[before.index('/-!'):]
if out.exists():assert out.read_text()==s
else:out.write_text(s)
build('certified-sparse-sc175-radius',native,['NoFourMUBs.X.Radius0175Sparse'])
if done('factored-global97') or done('fourier97-global'):raise SystemExit(0)
s=(t/'consume_factored_radius.py').read_text()
s=s.replace("'factored-release-radius'","'certified-sparse-sc175-radius'").replace('/Radius0175.olean','/Radius0175Sparse.olean').replace('mub6-factored-endpoint-20261203','mub6-sparse-endpoint-20261203')
s=s.replace("call('factored-joint-prepare'","call('sparse-joint-prepare'").replace("build('factored-group00'","build('sparse-group00'").replace("'factored-group00.log'","'sparse-group00.log'").replace("build('factored-all97'","build('sparse-all97'").replace("build('factored-global97'","build('sparse-global97'")
point='res=['
addition="""sc=pj/'MUB6Joint/Mixed/FourierSC175.lean';s=sc.read_text();assert s.count('import NoFourMUBs.X.Radius0175\\n')==1
sc.write_text(s.replace('import NoFourMUBs.X.Radius0175\\n','import NoFourMUBs.X.Radius0175Sparse\\n'))
"""
s=s.replace(point,addition+point,1);(t/'consume_sparse_pilot_and_atlas.py').write_text(s)
script('sparse-actual-radius-consumers','consume_sparse_pilot_and_atlas',w,t,e)
