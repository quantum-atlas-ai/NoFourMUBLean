"""Emit the real SC175 rank and five-mask certificate on both published label relations."""
from pathlib import Path
import argparse,hashlib,itertools,json,re,subprocess
from export_stagec_seed0_graph import bits,greedy_cover,saturation_cover,merge_classes
p=argparse.ArgumentParser(description=__doc__);p.add_argument('upstream',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
rev='827b48379bf52fc0272654afe54f682f7eb77036';src='kernel_atlas/lean/KernelAtlas/X/SC175/Rows2.lean'
text=subprocess.check_output(['git','-C',str(args.upstream),'show',rev+':'+src],text=True)
rows={int(i):(int(o),int(u)) for i,j,o,u in re.findall(r'noncomputable def rT_(\d+)_(\d+) \(_ : ℕ\) : ℕ × ℕ := \((\d+), (\d+)\)',text) if int(j)==int(i)+1}
assert set(rows)==set(range(408))
o,u=map(list,zip(*(rows[i] for i in range(408))))
assert sum(v.bit_count() for v in o)==44124 and sum(v.bit_count() for v in u)==109600
for i in range(408):
 assert all((o[j]>>i)&1 for j in bits(o[i])) and all((u[j]>>i)&1 for j in bits(u[i]))
ranks=[None]*408; covers=[None]*408;scopes=[None]*408;domain=(1<<408)-1;levels=[]
while domain:
 levels.append(domain);remaining=domain
 for v in bits(domain):
  m=u[v]&domain
  colors=greedy_cover(o,m)
  if len(colors)>5:colors=saturation_cover(o,m)
  if len(colors)<=5:
   ranks[v]=len(levels)-1;covers[v]=colors or [0];scopes[v]=m;remaining^=1<<v
 assert remaining!=domain
 domain=remaining
assert [x.bit_count() for x in levels]==[408,182,131,98,57,35]
masks,choice=merge_classes(o,scopes,covers)
choices=[list(itertools.islice(itertools.chain(cs,itertools.repeat(cs[-1])),5)) for cs in choice]
for i in range(408):
 assert ranks[i] in range(6)
 assert all(bool((levels[ranks[i]]>>j)&1)==(ranks[i]<=ranks[j]) for j in range(408))
 assert (u[i]&levels[ranks[i]])&~(masks[choices[i][0]]|masks[choices[i][1]]|masks[choices[i][2]]|masks[choices[i][3]]|masks[choices[i][4]])==0
 assert all((o[j]&masks[c])==0 for c in choices[i] for j in bits(masks[c]))
root=args.out/'KernelAtlas/X/SC175/ColorCertificate';root.mkdir(parents=True,exist_ok=True)
options='set_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
ns='NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate'
header=f'{options}namespace {ns}\n';end=f'end {ns}\n'
def array(xs):return '#['+', '.join(hex(i) for i in xs)+']'
def table(name,rows):
 sub=[array(rows[i:i+16]) for i in range(0,len(rows),16)];return f'private noncomputable def {name}Table : Array (Array Nat) := #[\n'+',\n'.join('  '+s for s in sub)+'\n]\n\n'+f'noncomputable def {name} (i : Nat) : Nat := ({name}Table.getD (i/16) #[]).getD (i%16) 0\n\n'
flat=[c for cs in choices for c in cs]
data=[header,table('orth',o),table('cross',u),table('rankValue',ranks),table('domain',levels),table('mask',masks),table('choiceIndex',flat),f'def maskCount : Nat := {len(masks)}\n',end];(root/'Data.lean').write_text(''.join(data))
checks='''noncomputable def color (v k : Nat) : Nat := mask (choiceIndex (5*v+k))
noncomputable def covered (v : Nat) : Nat :=
  color v 0 ||| (color v 1 ||| (color v 2 ||| (color v 3 ||| color v 4)))
noncomputable def bounds (v : Nat) : Bool :=
  (List.range 5).all fun k => decide (choiceIndex (5*v+k) < maskCount)
noncomputable def subsetCheck (v : Nat) : Bool :=
  ((decide (rankValue v < 6)) && bounds v) && (((cross v &&& domain (rankValue v)) ||| covered v) == covered v)
noncomputable def domainCheck (k j : Nat) : Bool :=
  (domain k).testBit j == decide (k ≤ rankValue j)
noncomputable def symmetryCheck (v j : Nat) : Bool :=
  (cross v).testBit j == (cross j).testBit v
noncomputable def maskCheck (k j : Nat) : Bool :=
  !(mask k).testBit j || ((orth j &&& mask k) == 0)
noncomputable def maskRow (k : Nat) : Bool := (List.range 408).all (maskCheck k)
noncomputable def symRow (v : Nat) : Bool := (List.range 408).all (symmetryCheck v)
noncomputable def domainRow (k : Nat) : Bool := (List.range 408).all (domainCheck k)
noncomputable def rowsPass (p : Nat → Bool) (s n : Nat) : Bool :=
  (List.range n).all fun j => p (s+j)
'''
(root/'Checks.lean').write_text('import KernelAtlas.X.SC175.ColorCertificate.Data\n\n'+header+checks+end)
groups=[('Masks','maskRow',len(masks),8),('Sym','symRow',408,8),('Covers','subsetCheck',408,64),('Domains','domainRow',6,2)]
exports=[];imports=[]
for name,op,count,stride in groups:
 rec=[]
 for s in range(0,count,stride):
  k=min(stride,count-s);module=f'{name}{s:04}';decl=f'check{name}{s:04}';imports.append('import KernelAtlas.X.SC175.ColorCertificate.'+module);rec.append((s,k,decl))
  (root/(module+'.lean')).write_text('import KernelAtlas.X.SC175.ColorCertificate.Checks\n\n'+header+f'theorem {decl} : rowsPass {op} {s} {k} = true := by decide +kernel\n'+end)
 exports.append([name,op,count,rec])
report={'release':rev,'rows_sha256':hashlib.sha256(text.encode()).hexdigest(),'domains':[x.bit_count() for x in levels],'masks':len(masks),'source_orthogonal_bits':44124,'source_cross_bits':109600,'exports':exports}
(args.out/'sc175-color-certificate.json').write_text(json.dumps(report,indent=2)+'\n')
print('408 source rows, domains',report['domains'],len(masks),'globally independent templates,',len(imports),'finite proof chunks',flush=True)
