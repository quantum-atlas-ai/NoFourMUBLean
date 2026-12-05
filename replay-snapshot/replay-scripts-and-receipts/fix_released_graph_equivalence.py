from continue_proofs_dec03 import w,q,r,strict,t,native,build
from pathlib import Path
import json,hashlib
geo=t/'sc175-native-shared-geometry';rel=Path('kernel_atlas/lean/KernelAtlas/X/SC175/ColorCertificate/Released.lean')
pat='let e : Fin 6 ≃ I6 := finSumFinEquiv.symm';repl='let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm'
files=[t/'ColorReleased.lean',t/'native-color-overlay/pursuits/mub6/sources/no-four-mubs/sc175/Released.lean',*(p/rel for p in [native,geo,w/'.lake/mub6-upstream',q/'.lake/mub6-upstream',strict/'.lake/mub6-upstream'])]
for f in files:
 if not f.is_file():continue
 s=f.read_text()
 if repl in s:continue
 assert s.count(pat)==1
 new=f.with_suffix('.lean.fixed');new.write_text(s.replace(pat,repl));new.replace(f)
p=t/'factored-original-row-bindings.json';d=json.loads(p.read_bytes());key=rel.as_posix()
after=hashlib.sha256((native/rel).read_bytes()).hexdigest()
if d[key]['after']!=after:
 prev=hashlib.sha256((native/rel).read_text().replace(repl,pat).encode()).hexdigest()
 assert prev==d[key]['after'];d[key]['untyped_equiv_before']=prev;d[key]['after']=after
 p.write_text(json.dumps(d,indent=2)+'\n')
build('sc175-released-408-graph',geo,['KernelAtlas.X.SC175.ColorCertificate.Released'],10)
