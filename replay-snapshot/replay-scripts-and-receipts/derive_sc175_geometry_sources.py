from pathlib import Path
import difflib,json,sys,hashlib
from continue_proofs_dec03 import t,w
sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from project_sc175_arithmetic import declarations,source_text
up=t.parent/'mub6-intake-20261201/no-four'
checks=json.loads((t/'sc175-light-qa/declaration-source-sha256.json').read_bytes()) if (t/'sc175-light-qa/declaration-source-sha256.json').exists() else json.loads((t/'regenerated-light-cell04/declaration-source-sha256.json').read_bytes())
print(list(checks)[:4])
for g in sorted((t/'sc175-light-full-overlay/KernelAtlas').rglob('*.lean')):
 m=str(g.relative_to(t/'sc175-light-full-overlay/KernelAtlas').with_suffix(''))
 if 'SC175Replay' in m:continue
 original=source_text(up,m);new=g.read_text();dec=declarations(original)
 removed=[s for n,s in dec.items() if n not in declarations(new)]
 lines=original.splitlines(keepends=True);offs=[0]
 for l in lines:offs.append(offs[-1]+len(l))
 from bisect import bisect_left
 skip=set();starts=set()
 for block in removed:
    pos=original.index(block)
    a=bisect_left(offs,pos);b=bisect_left(offs,pos+len(block));assert offs[a]==pos
    if a and lines[a-1].rstrip().endswith('-/'):
        begin=a-1
        while begin>0 and not lines[begin].startswith('/--'):begin-=1
        if lines[begin].startswith('/--'):a=begin
    while a and lines[a-1].startswith('set_option ') and lines[a-1].rstrip().endswith(' in'):a-=1
    skip.update(range(a,b));starts.add(a)
 extra='import KernelAtlas.SC175Replay.'+('Data' if '/' in m else 'Numerics')+'\n'
 got=extra+''.join(('\n' if i in starts else '') if i in skip else l for i,l in enumerate(lines))
 if got==new:print(m,'matched',len(removed));continue
 print(m,'diff',len(got)-len(new));show=list(difflib.unified_diff(got.splitlines(),new.splitlines(),n=1));print('\n'.join(x[:110] for x in show[:14]))
