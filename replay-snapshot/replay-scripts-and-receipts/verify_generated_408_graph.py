from continue_proofs_dec03 import t,w,env
from pathlib import Path
import shutil,hashlib,json,subprocess,sys,fcntl
base=Path('pursuits/mub6');lib=base/'sources/no-four-mubs';mat=lib/'materialize_sc175_windows.py';exp=base/'experiments/export_sc175_color_cover.py'
old=lib/'sc175/window-geometry/Released.lean';new=lib/'sc175/ReleasedGraph.lean';note=base/'notes/sc175-released-graph.json'
area=Path('kernel_atlas/lean/KernelAtlas/X/SC175')
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 dest=t/'portable-native-408-graph-source'
 if not dest.is_dir():subprocess.run([sys.executable,'-B',w/mat,dest],cwd=w,env=env,check=True)
 geo=t/'sc175-native-shared-geometry';fresh=dest/'geometry';src=geo/area
 objects=geo/'.lake/build/ir/KernelAtlas/X/SC175/ColorCertificate';data=json.loads((objects/'Released.setup.json').read_bytes())['importArts']
 names=['KernelAtlas.X.SC175.ColorCertificate.Released']+[k for k in data if k.startswith('KernelAtlas.X.SC175.ColorCertificate.') or k=='KernelAtlas.X.SC175.RowValues']
 def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 rows={}
 for m in names:
  rel=Path('kernel_atlas/lean')/Path(*m.split('.')).with_suffix('.lean')
  assert (fresh/rel).read_bytes()==(geo/rel).read_bytes(),m
  rows[m]=H(fresh/rel)
 assert len(rows)==177
 d=json.loads((w/note).read_bytes());d.update(portable_target='KernelAtlas.X.SC175.ColorCertificate.Released',materializer=mat.as_posix(),reproduced_graph_modules=len(rows),graph_source_manifest_sha256=hashlib.sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest())
 (w/note).write_text(json.dumps(d,indent=2)+'\n')
 ps=list(map(str,[mat,exp,old,new,note]))
 for cmd in (['add','-A','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: regenerate the native geometric obstruction from all original graph rows','--',*ps]):subprocess.run(['git',*cmd],cwd=w,check=True)
 print('Matched',len(rows),'original graph modules from a fresh local materialization.',flush=True)
