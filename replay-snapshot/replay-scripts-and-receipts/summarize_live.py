"""Read the named proof stages and print only mathematically relevant recent messages."""
from pathlib import Path
import re,json,datetime
p=Path.cwd();now=datetime.datetime.now().astimezone();state={}
for key in ['sc175-segmented-cell03','factored-release-physics','strict-qa-native-scgraph','pilot-c1-and-caps','pilot-c1-caps-repaired','pilot-physical-t0','pilot-general-frame','pilot-actual-centers','group00-cap-global-repaired','group00-reciprocal-global','sc175-pair-screen','tao023-graph034','first-tree-digests-017','first-light-physical-1102','first-complete-physical-graph','tao-while-relinking-023','strict-qa-physical-2346']:
 f=p/(key+'.log');flag=p/(key+'.exit')
 if not f.exists():continue
 lines=f.read_text(errors='replace').splitlines();events=[v for v in lines if re.match(r'^(?:✔ |ℹ \[.*\] Built |✖ |error: |Build completed|release-direct |second-order |combined )',v)];errors=[v for v in lines if v.startswith('error:') and 'build failed' not in v];
 state[key]=[flag.read_text().strip() if flag.exists() else ('active' if any(v.startswith('Running as') for v in lines) else 'pool'),(errors[-1] if errors else events[-1] if events else '')[:160]]
for prefix in ['first-short-Slab','sc175-light-cells-']:
 f=max(p.glob(prefix+'*.log'),key=lambda f:f.stat().st_mtime,default=None)
 if f:
    items=[v for v in f.read_text(errors='replace').splitlines() if v.startswith(('✔ ','error:','ℹ ')) and ('Seed0Native.Slab' in v or 'Subslabs.Cell' in v or 'error:' in v)]
    state[prefix]=[f.stem,items[-1][:155] if items else 'pending']
prev=p/'progress-index-last.json';old=json.loads(prev.read_bytes()) if prev.exists() else {}
print(now.strftime('%H:%M:%S'),{k:v for k,v in state.items() if old.get(k)!=v},flush=True);prev.write_text(json.dumps(state))
