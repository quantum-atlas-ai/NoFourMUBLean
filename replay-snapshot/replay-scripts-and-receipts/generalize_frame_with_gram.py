"""Use the certified norm inequality when a release stores a larger outward bound for the same frame."""
import json,os,re,sys,shutil,subprocess,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);d=t/'group00-frame-budget';rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
src=w/rel/'SeedAtlasMatchedPhaseError.lean';s=src.read_text()
start=s.index('theorem phase_error_in_bounds ');stop=s.index(' := by\n',start)
signature=s[start:stop];s=s[:start]+s[start:].replace('theorem phase_error_in_bounds','theorem phase_error_of_frame_le',1).replace(' = (limits.x : ℝ))',' ≤ (limits.x : ℝ))',1)
old='(normal_bound z).trans (by rw [← frameSize]; exact mul_le_mul_of_nonneg_left nz x0)'
assert s.count(old)==1
s=s.replace(old,'(normal_bound z).trans ((mul_le_mul_of_nonneg_left nz x0).trans\n      (mul_le_mul_of_nonneg_right frameSize ((norm_nonneg z).trans nz)))')
sig='''/-- An exactly calibrated frame is a special case of the operator-norm inequality. -/
'''+signature+''' :=
  phase_error_of_frame_le limits ok frameSize.le q storedCenter u storedU h p z tube h2 center first

'''
s=s.replace('/-- The phase estimate specialized',sig+'/-- The phase estimate specialized')
(d/rel).mkdir(parents=True,exist_ok=True);(d/rel/src.name).write_text(s)
src=w/rel/'SeedAtlasSourceEnclosure.lean';s=src.read_text()
start=s.index('theorem enclosure_in_bounds ');stop=s.index(' := by\n',start)
sig=s[start:stop]
s=s[:start]+s[start:].replace('theorem enclosure_in_bounds','/-- An outward frame-norm bound suffices for the original physical chart on its closed parameter ball. -/\ntheorem enclosure_of_frame_le',1).replace(' = (limits.x : ℝ))',' ≤ (limits.x : ℝ))',1).replace('MatchedPhaseError.phase_error_in_bounds limits ok frameSize','MatchedPhaseError.phase_error_of_frame_le limits ok frameSize',1)
assert s.count('theorem enclosure_of_frame_le')==1
s=s.replace('/-- Apply the original contraction', '/-- Recover the exact-frame formulation used by the first seed. -/\n'+sig+' :=\n  enclosure_of_frame_le limits ok frameSize.le conv\n\n/-- Apply the original contraction')
(d/rel/src.name).write_text(s)
m=d/'MUB6Joint/Mixed/Group00FrameBound.lean';m.parent.mkdir(parents=True,exist_ok=True)
decls=[]
for n in [2346,2569,2598,2634]:
 decls.append(f"""/-- The release's outward frame estimate gives a physical contraction consumer at seed {n}. -/
theorem enclosure{n} (conv : RowConvention) : SourceEnclosure.BoundedEnclosure bound{n} conv := by
  apply SourceEnclosure.enclosure_of_frame_le bound{n} checked{n}.1
  exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [NormalBasis.frameBound, bound{n}])
""")
m.write_text('''import MUB6Joint.Mixed.Group00Scalars
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Group00Scalars
open QatlibOpenQuestions.MUB6.SeedAtlas
open PublishedProjection (RowConvention)
'''+ '\n'.join(decls)+'\nrun_cmd do\n  for decl in #['+', '.join(chr(96)*2+'enclosure'+str(n) for n in [2346,2569,2598,2634])+'] do\n    for ax in ← Lean.collectAxioms decl do\n      unless #['+', '.join(chr(96)*2+v for v in ['propext','Classical.choice','Quot.sound'])+'].contains ax do\n        throwError "{decl} uses {ax}"\n#print axioms enclosure2346\nend MUB6Joint.MixedFourier.Group00Scalars\n')
todo=['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure'];seen=set()
while todo:
 mod=todo.pop()
 if mod in seen:continue
 seen.add(mod);file=Path(*mod.split('.')).with_suffix('.lean')
 if not (d/file).exists():(d/file).parent.mkdir(parents=True,exist_ok=True);shutil.copy2(w/file,d/file)
 todo.extend(re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',(d/file).read_text(),re.M))
while not (t/'pilot-physical-t0.exit').exists():time.sleep(8)
p=t/'group00-geometry-qa'
for f in d.rglob('*.lean'):
 dst=p/f.relative_to(d);dst.parent.mkdir(parents=True,exist_ok=True)
 if f.name=='SeedAtlasNormalGram.lean' and dst.is_file():
  assert f.read_bytes()==(w/f.relative_to(d)).read_bytes() and dst.read_bytes()==(t/'pilot-gram-kernel'/f.relative_to(d)).read_bytes()
 elif dst.exists():assert dst.read_bytes()==f.read_bytes()
 else:shutil.copy2(f,dst)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'pilot-general-frame.log').open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00FrameBound'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'pilot-general-frame.exit').write_text(str(rc)+'\n');sys.exit(rc)
