"""Continue the authentic first-seed subL decisions on the verified numerical closure, with bounded suffix checks."""
import ast,hashlib,json,re,sys
from pathlib import Path
from continue_proofs_dec03 import t,w,q,build
p=t/'seed0-light-qa';base=p/'MUB6Joint/Seed0Native';stream=t/'seed0-short'
assert (t/'first-light-physical-1102-closed-literal.exit').read_text().strip()=='0'
hdr='import MUB6Joint.FirstArithmetic.Steps\nimport MUB6Joint.FirstArithmetic.Owners\nimport Lean.Util.CollectAxioms\n\n'
prim=re.compile(r'theorem (ok_[^ ]+) : (.+) suffix(\d+) = some suffix(\d+) := by decide \+kernel\n\n')
cells=[];digest=hashlib.sha256()
def put(path,s):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_text()==s,path
 else:path.write_text(s)
for src in sorted(stream.glob('Slab*.lean')):
 name=src.stem;nm=Path('MUB6Joint/FirstArithmetic/Parts')/name
 file=stream/('native-'+name[4:].replace('_','-')+'.json');data=file.read_bytes();assert data==(t/'seed0-reviewed'/file.name).read_bytes();words=json.loads(data);digest.update(len(data).to_bytes(8,'big'));digest.update(data)
 s=src.read_text();s=s[s.index('set_option autoImplicit'):];scope='MUB6Joint.Seed0Native.'+name
 assert f'namespace {scope}\n' in s and f'end {scope}\n' in s
 core=f'subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_{int(name[4:6])} T2_{int(name[7:])} L3 L4 L5 hints = true'
 assert 'theorem checked : '+core in s;cells.append((len(words),name));assert s.count('def hints : List ℕ :=')==1
 if 'private def suffix' not in s:
  a=ast.literal_eval(re.search(r'def hints : List ℕ := (\[.*\])',s)[1]);assert a==words;put(base/src.name,hdr+s);continue
 start=s.index('private theorem prepend');a=s.index('private def suffix');b=s.index('\n\n',a);tail=s.index('def hints : List ℕ :=')
 prefix=s[:start];end=f'\nend {scope}\n'
 offsets=s[a:b].splitlines();assert offsets[0]==f'private def suffix{len(words)} : List ℕ := []'
 pos=len(words)
 for l in offsets[1:]:
  m=re.fullmatch(r'private def suffix(\d+) : List ℕ := (\[.*\]) \+\+ suffix(\d+)',l)
  begin=int(m[1]);assert int(m[3])==pos and ast.literal_eval(m[2])==words[begin:pos] and 0<pos-begin<=256
  pos=begin
 assert pos==0
 put(p/nm/'Data.lean',hdr+prefix+'\n'.join(x.removeprefix('private ') for x in offsets)+'\n'+end)
 body=s[start:a]+s[b:tail].lstrip('\n');pieces=[x for x in re.split(r'(?=^private (?:theorem|noncomputable def) )',body,flags=re.M) if x.strip()];assert ''.join(pieces)==body
 prev='Data';chunks=[];group=[];chars=0
 for dec in pieces:
  v=dec.removeprefix('private ');m=prim.fullmatch(v)
  if m:
   i,j=int(m[3]),int(m[4]);assert 0<=j-i<=256
   v=(f'theorem {m[1]} : {m[2]} suffix{i} = some suffix{j} := by\n  first\n'
      f'  | exact (show ∀ tail : List ℕ, {m[2]} ({words[i:j]} ++ tail) = some tail from by\n      intro tail\n      rfl) suffix{j}\n  | decide +kernel\n\n')
  if group and (chars>52000 or len(group)>=92):chunks.append(group);group=[];chars=0
  group.append(v);chars+=len(v)
 chunks.append(group)
 def imports(prev):return 'import '+'.'.join((*nm.parts,prev))+'\n\n'
 for idx,part in enumerate(chunks):
  tag=f'Part{idx:03}';put(p/nm/(tag+'.lean'),imports(prev)+prefix+''.join(part)+end);prev=tag
 put(base/src.name,imports(prev)+prefix+s[tail:])
assert len(cells)==144 and sum(x for x,_ in cells)==326422
whole=(q/'.lake/mub6-joint/work/package/MUB6Joint/Seed0Native/Whole.lean').read_text();a=whole.index('  intro c₁ h₁ c₂ h₂');b=whole.index('/-- The original continuous',a)
main='\n'.join('import MUB6Joint.Seed0Native.'+n for _,n in sorted(cells,key=lambda x:x[1]))+'''
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
namespace MUB6Joint.Seed0Native
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- The complete 326422-word tree accepts the physical first-seed label predicate on the published root lists. -/
theorem integer_checks : ∀ c₁ ∈ L1, ∀ c₂ ∈ L2, ∃ hs, subL cfg t2cfg MUB6Joint.HintOwners.hinted c₁ c₂ L3 L4 L5 hs = true := by
'''+whole[a:b]+'''#print axioms integer_checks
run_cmd do
  for ax in ← Lean.collectAxioms ``integer_checks do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native
'''
put(p/'MUB6Joint/FirstArithmetic/Whole.lean',main)
print('144 actual slabs,',sum(n for n,_ in cells),'words; byte-stream aggregate',digest.hexdigest(),flush=True)
old={x['module'].split('.')[-1] for x in json.loads((w/'pursuits/mub6/notes/seed0-native-local-continuation.json').read_bytes())['slabs']}
obj=q/'.lake/mub6-joint/work/package/.lake/build/lib/lean/MUB6Joint/Seed0Native'
old.update(x.stem for x in obj.glob('Slab*.olean'));left=[n for _,n in sorted(cells) if n not in old]
pilot=[n for n in left if 450<=next(v for v,k in cells if k==n)<=750][:1]
build('first-light-stage1-segmented',p,['MUB6Joint.Seed0Native.'+n for n in pilot]);print('original physical decision',pilot,flush=True)
for i in range(0,len(left),6):
 group=left[i:i+6]
 build('first-light-original-batch-'+group[0],p,['MUB6Joint.Seed0Native.'+n for n in group]);print('verified first-source numeric batch',group,flush=True)
build('first-light-original-all144',p,['MUB6Joint.FirstArithmetic.Whole'])
