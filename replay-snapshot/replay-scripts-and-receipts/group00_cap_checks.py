"""Check only the original four sphere covers and their whole-ball scalar budgets at the common OQ pins."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);p=t/'group00-geometry-qa';p.mkdir(exist_ok=True)
q=w/'.lake/mub6-joint/work/package'
ref=json.loads((q/'lake-manifest.json').read_bytes());math=next(j for j in ref['packages'] if j['name']=='mathlib');assert math['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
m=json.loads((q/'.lake/packages/mathlib/lake-manifest.json').read_bytes());names={d['name'] for d in m['packages']};other=[dict(d,inherited=True) for d in ref['packages'] if d['name'] in names];assert len(other)==len(names)
m['packages']=[dict(math,inherited=False,inputRev=math['rev']),*other];m.update(name='Mub6LocalCharts',lakeDir='.lake',fixedToolchain=False,packagesDir='.lake/packages')
(p/'lake-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
(p/'lakefile.toml').write_text('name = "Mub6LocalCharts"\nplatformIndependent = true\nallowNonModules = true\n[leanOptions]\nautoImplicit = false\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "'+math['rev']+'"\n[[lean_lib]]\nname = "QatlibOpenQuestions"\n[[lean_lib]]\nname = "MUB6Joint"\n')
shutil.copy2(w/'lean-toolchain',p/'lean-toolchain')
def put(f,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert dst.read_bytes()==f.read_bytes(),dst
 else:shutil.copy2(f,dst)
base='QatlibOpenQuestions.OpenQuestions.MUB6';todo=[base+'.'+n for n in ['SeedAtlasWholeBall','SeedAtlasPolarCover','FourierSeedEnclosures.Group00']];seen=set()
while todo:
 mod=todo.pop()
 if mod in seen:continue
 seen.add(mod);rel=Path(*mod.split('.')).with_suffix('.lean');s=w/rel;put(s,p/rel)
 for line in s.open():
  hit=re.match(r'^(?:public )?import ([\w.]+)',line)
  if hit and hit[1].startswith('QatlibOpenQuestions.'):todo.append(hit[1])
  elif line.startswith('/-'):break
info=json.loads((t/'group00-source-caps/charts.json').read_bytes())
for i,c,tag,module in info:
 src=t/'group00-source-caps'/tag;dst=p/Path(*base.split('.'))/'PolarAtlasBatch'/tag
 for f in src.glob('*.lean'):put(f,dst/f.name)
mixed=p/'MUB6Joint/Mixed';mixed.mkdir(parents=True,exist_ok=True)
put(t/'group00-c1-scalars/Group00Scalars.lean',mixed/'Group00Scalars.lean')
lines=[*(f'import {mod}' for _,_,_,mod in info),'import '+base+'.FourierSeedEnclosures.Group00','import Mathlib.Tactic.FinCases','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','namespace MUB6Joint.MixedFourier.PilotCaps','open QatlibOpenQuestions.MUB6.SeedAtlas.Polar','open QatlibOpenQuestions.MUB6.FourierSeedReuse','','/-- The cap families follow the order of the four checked source enclosures. -/','def published : Fin 4 → (Σ m : Nat, Fin m → Cap) :=','  !['+', '.join(f'⟨{c}, Generated.{tag}.caps⟩' for _,c,tag,_ in info)+']','','private theorem source_radius : ∀ i : Fin 4, 0 < (Group00.records.get i).2.val.radius := by decide +kernel','','/-- At the released radius every boundary direction lies in one of this same seed’s published caps. -/','theorem covers (i : Fin 4) {w : Fin 4 → ℝ}','    (hw : Real.sqrt (∑ k, w k ^ 2) = ((Group00.records.get i).2.val.radius : ℝ)) :','    ∃ j, ((published i).2 j).Hits ((Group00.records.get i).2.val.radius : ℝ) w := by','  have positive : 0 < ((Group00.records.get i).2.val.radius : ℝ) :=','    (Rat.cast_pos (K := ℝ)).mpr (source_radius i)','  fin_cases i',*(f'  · exact Generated.{tag}.sphereCovered positive hw' for _,_,tag,_ in info),'','#print axioms covers','run_cmd do','  for ax in ← Lean.collectAxioms '+chr(96)*2+'covers do','    unless #['+', '.join(chr(96)*2+x for x in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','      throwError "unexpected axiom {ax}"','end MUB6Joint.MixedFourier.PilotCaps','']
(mixed/'Group00Caps.lean').write_text('\n'.join(lines))
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
res=['--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
def call(key,args):
 with (t/(key+'.log')).open('w') as f:rc=subprocess.call([str(e),'--project','.',*args],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,flush=True);return rc
if call('pilot-cap-prepare',['prepare',*res]):sys.exit(1)
sys.exit(call('pilot-c1-and-caps',['run','--no-prepare',*res,'--','lake','build','MUB6Joint.Mixed.Group00Scalars','MUB6Joint.Mixed.Group00Caps']))
