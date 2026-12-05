"""Emit the pure packed-data proofs and the unchanged SC175 checker over their actual suffixes."""
import argparse
import ast
import hashlib
import itertools
import json
from pathlib import Path
import re

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('generator',type=Path);p.add_argument('records',type=Path)
p.add_argument('originals',type=Path);p.add_argument('output',type=Path);p.add_argument('names',nargs='*')
args=p.parse_args()
generator=ast.parse(args.generator.read_text())
nodes=[x for x in generator.body if isinstance(x,ast.FunctionDef) and x.name in {'hint_boundaries','lean_slab_parts'}]
assert any(x.name=='lean_slab_parts' for x in nodes)
lib={'itertools':itertools}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<locked physical bin traversal>','exec'),lib)
base=args.output/'KernelAtlas/X/SC175'
for sub in ['HintData','Subslabs']:(base/sub).mkdir(parents=True,exist_ok=True)
ns='NoFourMUBs.KernelAtlas.X.SC175'
for f in sorted(args.records.glob('Cell*.json')):
    if args.names and f.stem not in args.names:continue
    record=json.loads(f.read_bytes());a,b=record['cell']; cell=f.stem; replay=f'Replay{a:02}_{b:02}'
    orig=(args.originals/(cell+'.lean')).read_text()
    decl=next(line for line in orig.splitlines() if line.startswith(f'noncomputable def hs_{a}_{b} '))
    m=re.fullmatch(r'noncomputable def hs_\d+_\d+ : List ℕ := unpackL (\d+) (\d+) (.+)',decl)
    width,total,packed=int(m[1]),int(m[2]),m[3]
    words=record['words']
    assert total==len(words) and len(record['cuts'])==1729
    numeric=int(re.search(r'0x([0-9a-f]+)',packed)[1],16)
    for group,shift in re.findall(r'Nat\.shiftLeft 0x([0-9a-f]+) (\d+)',packed):
        numeric|=int(group,16)<<int(shift)
    mask=(1<<width)-1
    assert all(x==((numeric>>(width*i))&mask) for i,x in enumerate(words)) and numeric>>(total*width)==0
    children={tuple(map(int,k.split(','))):v for k,v in record['children'].items()}
    body=lib['lean_slab_parts'](a,b,words,record['cuts'],children,257)
    body=body.replace(f'MUB6Joint.Seed0Native.Slab{a:02}_{b:02}',ns+'.'+replay)
    body=body.replace('import MUB6Joint.HintOwners\nimport MUB6Joint.HintTangentData',f'import KernelAtlas.X.SC175.L2Data\nimport KernelAtlas.X.SC175.HintData.{cell}')
    body=body.replace('MUB6Joint.HintSteps','KernelAtlas.X.SC175.ReplaySteps').replace('NoFourMUBs.KernelAtlas.Seed0Check',ns)
    body=body.replace('MUB6Joint.HintOwners.hinted','(leafLH labs2 labT2 408)')
    assert 'MUB6Joint' not in body
    left=body.index('private def suffix'); right=body.index('\n\n',left)
    source=body[left:right].splitlines()
    assert source[0]==f'private def suffix{total} : List ℕ := []'
    data=['import KernelAtlas.X.SC175.PackedSteps','import Lean.Elab.Command','import Lean.Util.CollectAxioms','',
          'set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
          'local notation "ℕ" => Nat', f'namespace {ns}','open NoFourMUBs.KernelAtlas',decl,f'namespace {replay}','',
          f'private def p{total} : Nat := 0',f'def suffix{total} : List Nat := []',
          f'private theorem ok{total} : unpackL {width} 0 p{total} = suffix{total} := rfl','']
    last=total
    for row in source[1:]:
        offset,literal,end=re.fullmatch(r'private def suffix(\d+) : List ℕ := (\[.*\]) \+\+ suffix(\d+)',row).groups()
        k,end=int(offset),int(end); n=end-k
        assert end==last and 0<n<=256 and ast.literal_eval(literal)==words[k:end]
        low=sum(word<<(width*j) for j,word in enumerate(words[k:end]))
        data.extend([f'private def d{k} : List Nat := {literal}',f'def suffix{k} : List Nat := d{k} ++ suffix{end}',
                     f'private def low{k} : Nat := {hex(low)}',f'private def p{k} : Nat := low{k} + (2^{width})^{n} * p{end}',
                     f'private theorem ok{k} : unpackL {width} {total-k} p{k} = suffix{k} :=',
                     f'  PackedSteps.concat (w := {width}) (n := {n}) (m := {total-end})',
                     f'    (lo := low{k}) (hi := p{end}) (front := d{k}) (back := suffix{end})',
                     f'    (by decide +kernel) (by decide +kernel) ok{end}',''])
        last=k
    assert last==0
    data.extend(['def hints : List Nat := suffix0','',f'theorem original : hs_{a}_{b} = hints := by',
                 f'  have same : {packed} = p0 := by decide +kernel',
                 f'  unfold hs_{a}_{b}', '  rw [same]', '  exact ok0','',
                 '#print axioms original','run_cmd do',
                 '  for ax in ← Lean.collectAxioms ``original do',
                 '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
                 '      throwError "unexpected axiom {ax}"',f'end {replay}',f'end {ns}',''])
    body=(body[:left]+body[right+2:]).replace('def hints : List ℕ := suffix0\n\n','')
    stmt=next(line.split(' := by decide +kernel')[0] for line in orig.splitlines() if line.startswith(f'theorem sub2_{a}_{b} '))
    body+='\n'.join(['',f'namespace {ns}','open NoFourMUBs.KernelAtlas',stmt+' := by',f'  rw [{replay}.original]',
                      f'  exact {replay}.checked',f'#print axioms sub2_{a}_{b}','run_cmd do',
                      f'  for ax in ← Lean.collectAxioms ``sub2_{a}_{b} do',
                      '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
                      '      throwError "unexpected axiom {ax}"',f'end {ns}',''])
    (base/'HintData'/(cell+'.lean')).write_text('\n'.join(data))
    (base/'Subslabs'/(cell+'.lean')).write_text(body)
    print(cell,total,len(source)-1,flush=True)
