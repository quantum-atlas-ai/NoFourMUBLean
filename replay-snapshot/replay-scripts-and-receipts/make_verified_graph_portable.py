from continue_proofs_dec03 import t,w,env
from pathlib import Path
import shutil,hashlib,json,subprocess,sys,fcntl
base=Path('pursuits/mub6');lib=base/'sources/no-four-mubs';mat=lib/'materialize_sc175_windows.py';exp=base/'experiments/export_sc175_color_cover.py'
old=lib/'sc175/window-geometry/Released.lean';new=lib/'sc175/ReleasedGraph.lean';note=base/'notes/sc175-released-graph.json'
area=Path('kernel_atlas/lean/KernelAtlas/X/SC175')
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 assert not (w/new).exists() and (w/old).is_file()
 (w/old).rename(w/new)
 s=(w/exp).read_text()
 k='    if hashlib.sha256(source).hexdigest() != ROWS_SHA:'
 assert s.count(k)==1;s=s.replace(k,'''    return decode_graph(source)


def decode_graph(source):
    """Check and decode the row file recovered from the pinned archive or Git tree."""
'''+k)
 a=s.index('    marker = b"set_option maxRecDepth');b=s.index('    root = Path(__file__)',a)
 chunk=s[a:b]
 chunk=chunk[:chunk.index('    row_source =')]+'''    return 'local notation "ℕ" => Nat\\nnamespace NoFourMUBs.KernelAtlas.X.SC175\\n'.encode() + body
'''
 key='def standalone_project(output, source):';s=s[:a]+'''    row_source = output / "KernelAtlas/X/SC175/Rows2.lean"
    row_source.write_bytes(row_declarations(source))
'''+s[b:];s=s.replace(key,'def row_declarations(source):\n    """Retain the 818 original row functions, with their original namespace."""\n'+chunk+'\n\n'+key)
 a='    source, orth, cross = release_graph(upstream)';assert s.count(a)==1
 s=s.replace(a,'''    write_graph(output, release_graph(upstream), standalone)


def write_graph(output, decoded, standalone=False):
    """Emit the same graph certificate for either geometric or standalone use."""
    source, orth, cross = decoded''')
 (w/exp).write_text(s)
 s=(w/mat).read_text()
 a='from project_sc175_arithmetic import GENERIC, declarations';s=s.replace(a,'from export_sc175_color_cover import decode_graph, row_declarations, write_graph\n'+a)
 k='        names = ["KernelAtlas." + key for key in GEOMETRY]'
 assert s.count(k)==1
 s=s.replace(k,'''        kernels = geometry / "kernel_atlas/lean"
        sc175 = kernels / "KernelAtlas/X/SC175"
        original_rows = (sc175 / "Rows2.lean").read_bytes()
        write_graph(kernels, decode_graph(original_rows))
        (sc175 / "RowValues.lean").write_bytes(row_declarations(original_rows))
        color = sc175 / "ColorCertificate"
        lookup = color / "SourceRows.lean"
        lookup_import = "import KernelAtlas.X.SC175.Rows2\\n"
        lookup_source = lookup.read_text()
        if lookup_source.count(lookup_import) != 1:
            raise ValueError("unexpected source row table import")
        lookup.write_text(lookup_source.replace(lookup_import, "import KernelAtlas.X.SC175.RowValues\\n"))
        shutil.copyfile(HERE / "sc175/ReleasedGraph.lean", color / "Released.lean")
'''+k+'''
        names.append("KernelAtlas.X.SC175.RowValues")
        names.extend("KernelAtlas.X.SC175.ColorCertificate." + path.stem for path in sorted(color.glob("*.lean")))''')
 (w/mat).write_text(s)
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
