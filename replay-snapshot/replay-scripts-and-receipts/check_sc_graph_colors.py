"""Read and independently verify the published SC175 graph. Try source-graph five-color eliminations."""
from collections import Counter
import sys,re,json,subprocess,itertools
from pathlib import Path
from export_stagec_seed0_graph import bits,greedy_cover,saturation_cover
up=Path(sys.argv[1]);rev='827b48379bf52fc0272654afe54f682f7eb77036';path='kernel_atlas/lean/KernelAtlas/X/SC175/Rows2.lean'
src=subprocess.check_output(['git','-C',str(up),'show',rev+':'+path],text=True)
rows={int(v):(int(o),int(u)) for v,last,o,u in re.findall(r'noncomputable def rT_(\d+)_(\d+) \(_ : ℕ\) : ℕ × ℕ := \((\d+), (\d+)\)',src) if int(last)==int(v)+1}
assert set(rows)==set(range(408))
o,u=map(list,zip(*(rows[i] for i in range(408))))
assert sum(v.bit_count() for v in o)==44124 and sum(v.bit_count() for v in u)==109600
for v,(ort,cross) in enumerate(zip(o,u)):
 assert all((o[z]>>v)&1 for z in bits(ort)) and all((u[z]>>v)&1 for z in bits(cross))
def find_clique(candidates,target):
 if target==0:return True
 while candidates.bit_count()>=target:
  b=candidates&-candidates;candidates-=b
  if find_clique(candidates&o[b.bit_length()-1],target-1):return True
 return False
domain=(1<<408)-1
while domain:
 actual=Counter();possible=0
 for v in bits(domain):
  scope=u[v]&domain
  if find_clique(scope,6):actual['contains_6']+=1;continue
  colors=greedy_cover(o,scope)
  if len(colors)>5:colors=saturation_cover(o,scope)
  actual[len(colors)]+=1
  if len(colors)<=5:possible|=1<<v
 print('vertices',domain.bit_count(),'verified neighborhoods',actual,flush=True)
 if not possible:break
 domain &= ~possible
