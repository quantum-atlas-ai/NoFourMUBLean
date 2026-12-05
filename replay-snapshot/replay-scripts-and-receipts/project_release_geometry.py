"""Generate the geometric source files that share the exact declarations with the small SC175 checker."""
from pathlib import Path
import hashlib,json,sys
w,t,up=map(Path,sys.argv[1:4]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from project_sc175_arithmetic import declarations,project,source_text
dest=t/'reproduced-sc175-geometry';dest.mkdir(exist_ok=True);project(up,dest)
manifest=json.loads((dest/'declaration-source-sha256.json').read_bytes())
def geometry_sources():
 modules={}
 for origin,digest in manifest.items():
  module,name=origin.split(':',1);modules.setdefault(module,{})[name]=digest
 for module,items in modules.items():
  source=source_text(up,module);decls=declarations(source);spans=[]
  for n,digest in items.items():
   body=decls[n]
   assert hashlib.sha256(body.encode()).hexdigest()==digest and source.count(body)==1,(module,n)
   a=source.index(body);end=a+len(body);before=source[:a].rstrip()
   if before.endswith('-/'):
    start=before.rfind('/-')
    if start>=0 and before.startswith('/--',start):a=start
   spans.append((a,end))
  spans.sort();assert all(p[1]<=q[0] for p,q in zip(spans,spans[1:]))
  for a,b in reversed(spans):source=source[:a]+source[b:]
  root='Data' if module.startswith('X/SC175/') else 'Numerics'
  yield Path('KernelAtlas')/(module+'.lean'),'import KernelAtlas.SC175Replay.'+root+'\n'+source
for rel,s in geometry_sources():
 f=dest/rel;f.parent.mkdir(exist_ok=True,parents=True);f.write_text(s)
 native=t/'sc175-factored-release/kernel_atlas/lean'/rel
 assert f.read_bytes()==native.read_bytes(),rel
for rel in [Path('KernelAtlas/SC175Replay/Numerics.lean'),Path('KernelAtlas/SC175Replay/Data.lean')]:assert (dest/rel).read_bytes()==(t/'sc175-factored-release/kernel_atlas/lean'/rel).read_bytes()
print('All 9 geometric modules and both shared numerical modules reproduced byte-for-byte from their 975 pinned definition bodies.')
