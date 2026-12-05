"""Read the literal bit packing of all published physical O/U pair hints in reverse-free row order."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
w,t,up=map(Path,sys.argv[1:4]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_sc175_color_cover import release_graph
rev='827b48379bf52fc0272654afe54f682f7eb77036';path='kernel_atlas/lean/KernelAtlas/X/SC175/Hints2.lean';_,o,u=release_graph(up);out=t/'sc175-pair-hints';out.mkdir(exist_ok=True)
raw=subprocess.check_output(['git','-C',up,'show',rev+':'+path]);sha=hashlib.sha256(raw).hexdigest()
assert sha=='dfb312e6466266b95cc7b2488725130217c9f0dcc40adda328c5ab8af393cda3'
assert raw==(w/'.lake/mub6-upstream'/path).read_bytes()
summary={}
for name,width,graph in [('HOr',58747,o),('HUr',58748,u)]:
 m=re.search(rf'^noncomputable def {name} : List ℕ := unpackL {width} 408 (.+)$',raw.decode(),re.M);assert m
 literal=m[1];matches=re.findall(r'0x([0-9a-f]+)',literal);n=len(matches)
 tokens=re.sub(r'0x[0-9a-f]+','v',literal)
 assert tokens=='(Nat.lor '*(n-1)+'(v)'+''.join(f' (Nat.shiftLeft v {k*65536}))' for k in range(1,n))
 assert all(len(s)<=16384 for s in matches)
 x=int(''.join([matches[-1],*(s.zfill(16384) for s in reversed(matches[:-1]))]),16)
 assert x.bit_length()<=408*width
 packed=x.to_bytes((408*width+7)//8,'little');M=(1<<144)-1;hits=[];nonedges=0;reverse=0
 for i in range(408):
  start=i*width;end=start+width;r=(int.from_bytes(packed[start//8:(end+7)//8],'little')>>(start%8))&((1<<width)-1)
  local=[(j,v) for j in range(408) if (v:=(r>>(j*144))&M)]
  assert sum(v<<(144*j) for j,v in local)==r
  for j,v in local:
   nonedges+=int(not((graph[i]>>j)&1));reverse+=int(i>j)
  hits.append(local)
 sizes=[len(row) for row in hits];source=out/(name+'.json');source.write_text(json.dumps(hits,separators=(',',':'))+'\n')
 summary[name]={'row_width':width,'nonzero':sum(sizes),'nonzero_on_removed_edges':nonedges,'lower_triangle_nonzero':reverse,'largest_row':max(sizes),'row0_indices':[j for j,v in hits[0]],'sparse_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}
print(summary,flush=True);(out/'source.json').write_text(json.dumps({'upstream':rev,'source_sha256':sha,'tables':summary},indent=2)+'\n')
