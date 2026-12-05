"""Build each packed hint equality using short independent Lean modules and certified numeric checkpoints."""
import argparse,itertools,json,re,sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('source',type=Path);p.add_argument('records',type=Path);p.add_argument('out',type=Path);p.add_argument('upstream',type=Path)
p.add_argument('names',nargs='+')
a=p.parse_args()
sys.path.insert(0,str(a.upstream/'kernel_atlas/generators'))
from kpack import split_text
root=a.out/'KernelAtlas/X/SC175';(root/'HintData').mkdir(parents=True,exist_ok=True)
options='set_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
for name in a.names:
    source=(a.source/'KernelAtlas/X/SC175/HintData'/(name+'.lean')).read_text()
    rec=json.loads((a.records/(name+'.json')).read_bytes())
    x,y=rec['cell'];words=rec['words'];count=len(words);replay=f'Replay{x:02}_{y:02}'
    ns='NoFourMUBs.KernelAtlas.X.SC175'
    base=f'KernelAtlas.X.SC175.HintParts.{name}'
    parts=root/'HintParts'/name;parts.mkdir(parents=True,exist_ok=True)
    m=re.search(r'^noncomputable def hs_\d+_\d+ : List ℕ := unpackL (\d+) (\d+) (.+)$',source,re.M)
    width=int(m[1]); assert int(m[2])==count
    number=0
    for v in reversed(words):number=(number<<width)|v
    assert m[3]==split_text(hex(number))
    lhs=source.index('private def d');end=source.index('def hints : List Nat')
    starts=list(re.finditer(r'^private def d(\d+) : List Nat := ',source[lhs:end],re.M))
    segs=[(int(m[1]),source[lhs+m.start():lhs+starts[j+1].start() if j+1<len(starts) else end]) for j,m in enumerate(starts)]
    base_text=source[:lhs].replace('private def p','noncomputable def p').replace('def suffix','noncomputable def suffix').replace('private theorem ok','theorem ok')
    base_text+=f'theorem lit{count} : p{count} = 0 := rfl\nend {replay}\nend {ns}\n'
    (parts/'Base.lean').write_text(base_text)
    prev='Base';high=count
    for pos in range(0,len(segs),32):
        group=segs[pos:pos+32];tag=f'Part{pos//32:03}';ks=[k for k,_ in group]
        body=''.join(s for _,s in group)
        body=body.replace('private def d','private noncomputable def d').replace('private def low','private noncomputable def low').replace('private def p','noncomputable def p').replace('def suffix','noncomputable def suffix').replace('private theorem ok','theorem ok')
        value=split_text(hex(number>>(width*ks[-1])))
        simp=', '.join(['p'+str(k) for k in reversed(ks)]+['lit'+str(high)])
        stmt=(f'\ntheorem lit{ks[-1]} : p{ks[-1]} = {value} := by\n'
              f'  simp only [{simp}] <;> decide +kernel\n')
        head=f'import {base}.{prev}\n\n{options}namespace {ns}.{replay}\nopen NoFourMUBs.KernelAtlas\n'
        (parts/(tag+'.lean')).write_text(head+body+stmt+f'end {ns}.{replay}\n')
        prev=tag;high=ks[-1]
    assert high==0
    final=f'''import {base}.{prev}
import Lean.Elab.Command
import Lean.Util.CollectAxioms

{options}namespace {ns}.{replay}
open NoFourMUBs.KernelAtlas

noncomputable def hints : List Nat := suffix0

theorem original : hs_{x}_{y} = hints :=
  (congrArg (unpackL {width} {count}) lit0.symm).trans ok0

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end {ns}.{replay}
'''
    (root/'HintData'/(name+'.lean')).write_text(final)
    print(name,count,len(segs),prev,flush=True)
