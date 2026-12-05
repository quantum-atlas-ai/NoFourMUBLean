"""Once all 97 direct exclusions succeed, check a global atlas with honest transferred Stage C evidence."""
from continue_proofs_dec03 import t,w,e,env,build,done,call
from pathlib import Path
import sys,os,time,shutil,json,subprocess,hashlib
kit=t/'97-direct-atlas-assembly';kit.mkdir(exist_ok=True)
root=w/'pursuits/mub6/formalization/joint';rel=Path('MUB6Joint/Mixed')
core=(root/rel/'Core.lean').read_text()
m='/-- All original seed geometry';assert core.count(m)==1
new='''  | transfer (center : RMat6) (frame : Fin 4 → RMat6) (rH nC rC rF : ℝ)
      (cert : StageCCert center frame rH nC rC rF)
      (place : ∀ w ν, wnorm w ≤ r → frob ν ≤ n →
        ∃ δ : RMat6, Equivalent (phaseMat (P+(tang U w+ν))) (E (center+δ)) ∧ Admissible frame rH nC rC rF δ)

'''
core=core.replace(m,new+m)
m='/-- The image also excludes equivalent representatives.';assert core.count(m)==1
core=core.replace(m,'''  | transfer _ _ _ _ _ _ cert place =>
    obtain ⟨w,ν,hw,hn,he⟩ := S.enclosure hK
    obtain ⟨δ,eqv,ad⟩ := place w ν hw hn
    exact fun h => cert.excludes ad (quartetEdge_of_equivalent (equivalent_trans he eqv) h)

'''+m).replace('The two local methods exclude','The local methods exclude')
(kit/'Core.lean').write_text(core)
chart=(root/rel/'FourierChart.lean').read_text()
a=chart.index('/-- Install a checked');b=chart.index('noncomputable def checked_seed',a);c=chart.index(' := by\n',b)
sig=chart[b:c];body=chart[c:chart.index('#print axioms checked_seed',c)]
typ='Mixed.LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den) ((s.frame.lam:ℝ)/s.frame.den)'
method=sig.replace('def checked_seed ','def seedWithMethod ').replace('(x : XExclusion (7/40))','(method : '+typ+')')
chart=chart[:a]+'/-- Insert a proved local Stage C method at its certified real parameter chart. -/\n'+method+body.replace('method := checked_method s h x','method := method')+chart[a:c]+''' :=
  seedWithMethod s h (checked_method s h x) θ M o invertible matched

'''+chart[chart.index('#print axioms checked_seed',c):]
(kit/'FourierChart.lean').write_text(chart)
g=(t/'FourierCoverage.lean').read_text().replace('import MUB6Joint.Mixed.Fourier97','import MUB6Joint.Mixed.Direct97').replace('namespace MUB6Joint.MixedFourier.Released','namespace MUB6Joint.MixedFourier.DirectAtlas').replace('end MUB6Joint.MixedFourier.Released','end MUB6Joint.MixedFourier.DirectAtlas')
marker='/-- Install the real SC175';assert g.count(marker)==1
s='''open NoFourMUBs.StageC NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175
open MUB6Joint.MixedFourier.SourceTube

/-- The complete original SC175 certificate, transferred at the physical representative of this particular seed. -/
private noncomputable def directMethod (s : Witness) (places : Placed s) : '''+typ+''' := by
  let C := stageC2 (Rat.cast_nonneg.mpr (by decide +kernel)) PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl
  refine .transfer _ _ _ _ _ _ C ?_
  intro w ν hw hn
  let Q := center s + (tang (dirs s) w + ν)
  have err : frob (Q-center s-tang (dirs s) w-wind 0) ≤ s.normal := by
    have reduced : Q-center s-tang (dirs s) w-wind 0 = ν := by ext i j; simp [Q,wind]
    rwa [reduced]
  exact places Q 0 w hw err

/-- Install a direct SC175 placement at the original oriented chart and exact atlas index. -/
private noncomputable def installed (i : Fin charts.length) (c1 : (charts.get i).Matched) : Mixed.SeedBallCert := by
  let j : Fin Whole.records.length := ⟨i.val,by simpa only [← same_entries,List.length_map] using i.isLt⟩
  have tab : (charts.get i).entry = Whole.records.get j := by
    simp [← same_entries,List.get_eq_getElem,j]
  have places : Placed (charts.get i).entry.2.val := by rw [tab]; exact Complete.original_placement j
  let a := charts.get i
  exact seedWithMethod _ a.entry.2.property (directMethod _ places) (fun k => (a.theta k:ℝ))
    ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

private theorem origin (i : Fin charts.length) (c1 : (charts.get i).Matched) : 0 ≤ (installed i c1).r := by
  change 0 ≤ ((charts.get i).entry.2.val.radius:ℝ)
  have h := (charts.get i).entry.2.property
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact_mod_cast h.2.1

'''
g=g.replace(marker,s+marker).replace('(charts.get i).install sc175 (c1 i)','installed i (c1 i)').replace('(charts.get i).origin_radius sc175 (c1 i)','origin i (c1 i)')
assert 'sc175 ' not in g and 'Complete.original_placement' in g
(kit/'DirectCoverage.lean').write_text(g)
while not done('direct-original-seed-exclusion-all97'):time.sleep(45)
# All modifications are confined to a separate joint project. The upstream package and OQ inputs stay anchored to the verified worktree.
project=t/'sc175-actual-direct-atlas-97';project.mkdir(exist_ok=True)
orig=w/'.lake/mub6-joint/work/package';up=w/'.lake/mub6-upstream'
def save(f,b):
 f.parent.mkdir(exist_ok=True,parents=True)
 if f.exists():assert f.read_bytes()==b,f
 else:f.write_bytes(b)
for n in ['lean-toolchain','MUB6Joint.lean']:save(project/n,(root/n).read_bytes())
for f in (root/'MUB6Joint').rglob('*.lean'):
 relf=f.relative_to(root)
 if relf in (rel/'Core.lean',rel/'FourierChart.lean'):continue
 save(project/relf,f.read_bytes())
for n in ['SourceTube','FourPlaced','FourPlacedExclusion','Direct97']:
 save(project/rel/(n+'.lean'),(orig/rel/(n+'.lean')).read_bytes())
for n in ['Core','FourierChart','DirectCoverage']:save(project/rel/(n+'.lean'),(kit/(n+'.lean')).read_bytes())
subprocess.run([sys.executable,'-B',w/'pursuits/mub6/experiments/export_fourier_chart_rows.py',project/rel/'ChartRows'],cwd=w,env=env,check=True)
config=(root/'lakefile.toml').read_text().replace('../../../../.lake/mub6-upstream',os.path.relpath(up,project)).replace('path = "../../../.."',f'path = "{os.path.relpath(w,project)}"')
save(project/'lakefile.toml',config.encode())
manifest=json.loads((orig/'lake-manifest.json').read_bytes())
for v in manifest['packages']:
 if v['type']=='path':v['dir']=os.path.relpath({'OQMUB6Replay':up,'QatlibOpenQuestions':w}[v['name']],project)
save(project/'lake-manifest.json',(json.dumps(manifest,indent=2)+'\n').encode())
# The local clone provides Git objects only. Every dependency is checked out at the manifest revision.
git_env=dict(env,GIT_ALLOW_PROTOCOL='file',GIT_LFS_SKIP_SMUDGE='1',GIT_TERMINAL_PROMPT='0')
for dep in manifest['packages']:
 if dep['type']!='git':continue
 area=project/'.lake/packages'/dep['name'];source=orig/'.lake/packages'/dep['name']
 def version(repo):
  return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],env=git_env,text=True).strip()
 assert version(source)==dep['rev']
 if not area.exists():
  area.parent.mkdir(parents=True,exist_ok=True)
  subprocess.run(['git','-c','core.hooksPath=/dev/null','clone','--local','--no-checkout','--quiet',source,area],env=git_env,check=True)
  subprocess.run(['git','-C',area,'-c','core.hooksPath=/dev/null','checkout','--quiet','--detach',dep['rev']],env=git_env,check=True)
  subprocess.run(['git','-C',area,'remote','set-url','origin',dep['url']],env=git_env,check=True)
 assert version(area)==dep['rev']
call('direct-global-97-offline-prepare',[e,'prepare','--offline','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','6GiB','--local-pool-cpu','4','--local-pool-mib','24576'],project)
build('direct-actual-global-consumer-97',project,['MUB6Joint.Mixed.DirectCoverage','MUB6Joint.Mixed.Group00CapTransfers'],10)
