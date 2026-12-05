"""Specialize the source's analytic implicit-side theorem to all eight genuine Group00 center boxes."""
from pathlib import Path
import re,os,subprocess,sys,shutil,time
w,t,e=map(Path,sys.argv[1:4]);dst=t/'group00-side-germs';root=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
lib=root/'SeedAtlasSideGerm.lean';f=dst/lib;f.parent.mkdir(exist_ok=True,parents=True)
s=(w/lib).read_text();assert s.count('private theorem germ_in_tube')==1
f.write_text(s.replace('private theorem germ_in_tube','/-- The unique side solution through the strict interior of a checked source box varies analytically. -/\ntheorem germ_in_tube'))
todo=['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm'];seen=set()
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);rel=Path(*n.split('.')).with_suffix('.lean');f=dst/rel;f.parent.mkdir(exist_ok=True,parents=True)
 if not f.exists():shutil.copy2(w/rel,f)
 todo.extend(re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',f.read_text(),re.M))
seeds=[2346,2569,2598,2634];decls=[]
m=dst/'MUB6Joint/Mixed/Group00Germs.lean';m.parent.mkdir(exist_ok=True,parents=True)
l=['import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm', *('import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record'+str(n) for n in seeds),'import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxHeartbeats 4000000','set_option maxRecDepth 20000','open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas','open Center Orientation SideGerm Trig Metric Filter','open scoped Topology','namespace MUB6Joint.MixedFourier.PilotGerms','']
l+=['/-- Equations, nonzero side determinant and the specified sign hold throughout a neighborhood of the source center. -/',
    'def OrientedGerm (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (positive : Bool) : Prop :=',
    '  ∃ s : Parameter → Space, AnalyticAt ℝ s (rationalPoint θ) ∧',
    '    s (rationalPoint θ) ∈ ball (rationalPoint p) c.ε ∧ equations (rationalPoint θ) (s (rationalPoint θ)) = 0 ∧',
    '    ∀ᶠ u in 𝓝 (rationalPoint θ), s u ∈ ball (rationalPoint p) c.ε ∧ equations u (s u) = 0 ∧',
    '      (sideMatrix (phase (s u))).det ≠ 0 ∧',
    '        (if positive then 0 < (signature (sideMatrix (phase (s u)))).im else (signature (sideMatrix (phase (s u)))).im < 0)','',
    'private theorem checked_germ (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (s t : AngleTable) (o : Bool)',
    '    (hc : c.check = true) (tight : (SideGerm.tight c).check = true)',
    '    (hs : anglesMatch s sideExponents p = true) (ht : anglesMatch t seedExponents θ = true)',
    '    (hf : fitsResidual c s t = true) (hj : fitsTube c s = true)',
    '    (hm : entryAnglesMatch s p = true) (ho : orientationCheck c s o = true) : OrientedGerm c θ p o := by',
    '  obtain ⟨g, analytic, center, eqn, near⟩ := germ_in_tube c hc tight (rationalPoint θ) (rationalPoint p)',
    '    (residual_contains c θ p s t hs ht hf) (tube_contains c p s hs hj)',
    '  refine ⟨g, analytic, center, eqn, ?_⟩','  filter_upwards [near] with y hy',
    '  exact ⟨hy.1, hy.2, orientation_in_ball c s p o hm ho (g y) (ball_subset_closedBall hy.1)⟩','']
for n in seeds:
 l+=['section','open Record'+str(n),'']
 for side,o in [('horizontal','true'),('vertical','false')]:
  d=f'{side}{n}';decls.append(d);l+=['/-- The published '+side+' box of seed '+str(n)+' carries its signed analytic side solution. -/',
     f'theorem {d} : OrientedGerm {side} {side}Theta {side}Center {o} :=',
     f'  checked_germ {side} {side}Theta {side}Center {side}Side {side}Seed {o} {side}_checks',
     '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
     '    (by decide +kernel) (by decide +kernel) (by decide +kernel)','']
 l+=['end','']
l+=['#print axioms '+n for n in decls];l+=['run_cmd do','  for decl in #['+', '.join(chr(96)*2+n for n in decls)+'] do','    for ax in ← Lean.collectAxioms decl do','      unless #['+', '.join(chr(96)*2+n for n in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','        throwError "{decl} uses {ax}"','end MUB6Joint.MixedFourier.PilotGerms',''];m.write_text('\n'.join(l))
while not (t/'pilot-actual-centers.exit').exists():time.sleep(10)
p=t/'group00-geometry-qa'
for f in dst.rglob('*.lean'):
 out=p/f.relative_to(dst);out.parent.mkdir(parents=True,exist_ok=True)
 if out.exists():
  if f.relative_to(dst)==lib:assert out.read_bytes() in [f.read_bytes(),(w/lib).read_bytes()]
  else:assert out.read_bytes()==f.read_bytes()
 shutil.copy2(f,out)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'pilot-analytic-centers.log').open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00Germs'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'pilot-analytic-centers.exit').write_text(str(rc)+'\n');sys.exit(rc)
