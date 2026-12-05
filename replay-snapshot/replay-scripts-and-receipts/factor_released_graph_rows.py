"""Retain the canonical row declarations once; the physical source keeps both of its original imports."""
from pathlib import Path
import hashlib,json,os,sys
t=Path(__file__).resolve().parent
def sumfile(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def install(project,light):
 base=project/'kernel_atlas/lean/KernelAtlas/X/SC175';r=base/'Rows2.lean';assert sumfile(r)=='efc53649b260c988e6292ffc055ab206ad482502404dabbb65daa8cbd2a899d3'
 orig=r.read_text();marker='set_option maxRecDepth 100000\n';body=orig[orig.index(marker):];assert body.count('noncomputable def ')==818
 pure=t/'sc175-color-proof/KernelAtlas/X/SC175/Rows2.lean'
 assert pure.read_text()=='local notation "ℕ" => Nat\nnamespace NoFourMUBs.KernelAtlas.X.SC175\n'+body
 adapter=base/'ColorCertificate/Released.lean';ref=base/'ColorCertificate/SourceRows.lean'
 old='import KernelAtlas.X.SC175.Rows2\n'
 assert ref.read_text().count(old)==1 and adapter.read_text().count(old)==1
 sources={
  base/'RowValues.lean':pure.read_text(),
  r:orig[:orig.index('/-!')]+'import KernelAtlas.X.SC175.RowValues\n\n'+orig[orig.index('/-!'):orig.index('namespace NoFourMUBs.')],
  ref:ref.read_text().replace(old,'import KernelAtlas.X.SC175.RowValues\n'),
  adapter:adapter.read_text().replace(old,'import '+('KernelAtlas.SC175Replay.Data' if light else 'KernelAtlas.X.SC175.L2Data')+'\n'),
 }
 records={}
 for f,s in sources.items():
  records[f.relative_to(project).as_posix()]={'before':sumfile(f) if f.exists() else None,'after':hashlib.sha256(s.encode()).hexdigest()}
 for f,s in sources.items():
  tmp=f.with_suffix('.row-bound-stage');tmp.write_text(s);os.replace(tmp,f)
 return records
if __name__=='__main__':
 root=t/'sc175-factored-release';log=t/'factored-release-physics.log'
 assert not (t/'factored-release-physics.exit').exists()
 if 'Running as unit:' in log.read_text():sys.exit('already admitted the baseline source; leave it intact')
 rec=install(root,True);(t/'factored-original-row-bindings.json').write_text(json.dumps(rec,indent=2)+'\n')
 print('Split 818 authenticated declarations; full geometry and the coloring now share the same definitions.')
