"""Partition one published physical sub-slab proof. Check each primitive on its exact consumed digits."""
import argparse,json,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('src',type=Path);p.add_argument('records',type=Path);p.add_argument('output',type=Path);p.add_argument('names',nargs='+');args=p.parse_args()
ns='NoFourMUBs.KernelAtlas.X.SC175'
for cell in args.names:
    record=json.loads((args.records/(cell+'.json')).read_bytes());a,b=record['cell'];words=record['words'];scope=ns+f'.Replay{a:02}_{b:02}'
    src=(args.src/'Subslabs'/(cell+'.lean')).read_text();start=src.index('private theorem prepend');stop=src.index('/-- Every original top-level bin accepts')
    pre=src[:start];end=src[stop:];assert 'import KernelAtlas.X.SC175.HintData.'+cell in pre and 'namespace '+scope in pre
    decls=re.split(r'(?=^private (?:theorem |noncomputable def ))',src[start:stop],flags=re.M);decls=[d for d in decls if d.strip()]
    assert ''.join(decls)==src[start:stop] and decls[0].startswith('private theorem prepend') and decls[-1].startswith('private theorem ok_root :')
    packages='KernelAtlas.X.SC175.PhysicalParts.'+cell
    base=args.output/'PhysicalParts'/cell;base.mkdir(parents=True,exist_ok=True)
    (args.output/'Subslabs').mkdir(exist_ok=True)
    previous=None;name=None;cur=[];cost=0;idx=0;primitive=0;total=0
    def emit():
        global name,previous,cur,cost,idx
        name=f'Part{idx:03}';imports=pre if previous is None else f'import {packages}.{previous}\n\n'+pre[pre.index('set_option'):];
        f=base/(name+'.lean');f.write_text(imports+''.join(cur)+f'end {scope}\n');previous=name;idx+=1;cur=[];cost=0
    for d in decls:
        text=d.removeprefix('private ')
        m=re.fullmatch(r'theorem (ok_[^ ]+) : (.+) suffix(\d+) = some suffix(\d+) := by decide \+kernel\n\n',text)
        if m:
            nm,call,lo,hi=m[1],m[2],int(m[3]),int(m[4]);assert 0<=hi-lo<=256
            # Reflexivity on a variable tail avoids comparing up to 18,506 unused digits. The original kernel decision remains a fallback.
            text=(f'theorem {nm} : {call} suffix{lo} = some suffix{hi} := by\n'
                f'  first\n  | exact (show ∀ tail : List ℕ, {call} ({words[lo:hi]} ++ tail) = some tail from by\n'
                f'      intro tail\n      rfl) suffix{hi}\n  | decide +kernel\n\n')
            primitive+=1
        if cur and (cost>52000 or len(cur)>=92):emit()
        cur.append(text);cost+=len(text);total+=1
    if cur:emit()
    assert previous is not None and primitive>0
    header=f'import {packages}.{previous}\n\n'+pre[pre.index('set_option'):]
    (args.output/'Subslabs'/(cell+'.lean')).write_text(header+end)
    print(cell,'parts',idx,'declarations',total,'primitive kernels',primitive,flush=True)
