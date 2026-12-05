from pathlib import Path
import json,re,time
w=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203')
r=Path('finite-progress/pursuits/mub6/notes')
for name in ['sc175-cell-and-seed0-composed','chart-and-scoped-SC175','fourier-group00-global-interface','sc175-group00-kernel','first-seed-complete-tree','fourier97-release','fourier97-global']:
    p=Path(name+'.log')
    flag=Path(name+'.exit')
    if not p.exists():continue
    hits=[]
    with p.open() as f:
        for line in f:
            if re.search(r"Built (MUB6Joint|KernelAtlas\.X\.SC175)|^error:|^Build completed successfully",line):hits.append(line.strip())
    print(name,(flag.read_text().strip() if flag.exists() else ''),'; '.join(hits[-3:]) if hits else 'pending')
for p in [r/'seed0-pair-rows-local-continuation.json',r/'tao-original-refinements/named-local-continuation.json']:
    d=json.loads(p.read_bytes());b=d['batches'][-1];print(p.name,b['batch'],b['stop'])
print('SC175 source-cell proof objects',len(list((w/'.lake/mub6-upstream/.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs').glob('*.olean'))))
