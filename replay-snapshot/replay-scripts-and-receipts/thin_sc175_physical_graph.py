"""Find the subset of published physical tests actually needed by the six-round color proof."""
from pathlib import Path
from collections import Counter
import hashlib,json,re,sys
t=Path(__file__).resolve().parent;w=t.parent/'mub6-single-pursuit-20261203';up=t.parent/'mub6-intake-20261201/no-four'
sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_sc175_color_cover import release_graph
from export_stagec_seed0_graph import bits
_,o,u=release_graph(up);full=(1<<408)-1
data=(t/'sc175-color-six-release/KernelAtlas/X/SC175/ColorCertificate/Data.lean').read_text()
def tab(name):
 part=data.split('def '+name+'Table : Array (Array Nat) := #[\n')[1].split('\n]')[0]
 return [int(v,16) for v in re.findall(r'0x[0-9a-f]+',part)]
rank,masks,choices,dom=map(tab,['rankValue','mask','choiceIndex','domain'])
assert len(rank)==408 and len(masks)==864
oc=[0]*408;uc=[0]*408;layers=[]
for v in range(408):
 d=dom[rank[v]];scope=u[v]&d;colors=[]
 for ident in choices[5*v:5*v+5]:
  # Restrict the merged independent mask to neighbors actually used at v.
  group=masks[ident]&scope
  for i in bits(group):oc[i]|=group
  colors.append(group)
 assert scope==__import__('functools').reduce(int.__or__,colors)
 layers.append(colors)
 for j in bits(d&~scope):uc[v]|=1<<j;uc[j]|=1<<v
for old,removed in [(o,oc),(u,uc)]:
 assert all(not (r&v) for r,v in zip(old,removed))
 assert all(((removed[j]>>i)&1) for i,r in enumerate(removed) for j in bits(r))
deletions=[oc,uc];hints=[];summary={}
for name,removed in zip('OU',deletions):
 h=json.loads((t/'sc175-pair-hints'/('H'+name+'r.json')).read_bytes())
 masks0=[sum(1<<j for j,_ in row) for row in h];hints.append(masks0)
 summary[name]={'critical_joint_ordered':sum((x&y).bit_count() for x,y in zip(masks0,removed)),'critical_removed_ordered':sum(x.bit_count() for x in removed),'published_joint':sum(x.bit_count() for x in masks0)}
# Try adding every previously unneeded joint U edge, symmetrically, by extending the color classes using original O.
candidate=[]
for i,r in enumerate(hints[1]):
 for j in bits(r):
  if j>i and uc[i]>>j&1:candidate.append((i,j))
def move(i,j):
 if rank[j]<rank[i]:return True,None
 ls=layers[i]
 # Prefer a choice with fewer newly needed joint orthogonality tests.
 best=min(((hints[0][j]&v&~oc[j]).bit_count(),v.bit_count(),k) for k,v in enumerate(ls) if not (o[j]&v)) if any(not(o[j]&v) for v in ls) else None
 return (False,None) if best is None else (True,best[2])
for i,j in candidate:
 z,a=move(i,j);y,b=move(j,i)
 if not(z and y):continue
 for v,k,other in [(i,a,j),(j,b,i)]:
  if k is None:continue
  group=layers[v][k];layers[v][k]|=1<<other
  for h in bits(group):oc[h]|=1<<other
  oc[other]|=group|1<<other
 uc[i]&=~(1<<j);uc[j]&=~(1<<i)
# The two symmetric supergraphs must still pass every original rank argument, independently of the search.
for v in range(408):
 join=0
 for cl in layers[v]:
  assert all((cl&~oc[i])==0 for i in bits(cl));join|=cl
 assert (dom[rank[v]]&~uc[v])&~join==0
for name,tests,h in zip('OU',deletions,hints):
 summary[name]['relaxed_joint_ordered']=sum((v&w).bit_count() for v,w in zip(tests,h))
 summary[name]['relaxed_removed_ordered']=sum(v.bit_count() for v in tests)
print(json.dumps(summary,indent=2),flush=True)
result={'rank':rank,'domain':list(map(hex,dom)),'orth':list(map(hex,[full^v for v in oc])),'cross':list(map(hex,[full^v for v in uc])),'covers':[list(map(hex,cs)) for cs in layers],'summary':summary}
(t/'sc175-relaxed-edge-layout.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
