"""Build all nineteen authentic same-corner rows at the four pilot source spheres."""
from pathlib import Path
import sys,shutil,re,os,time,subprocess,json
w,t,e=map(Path,sys.argv[1:4]);p=t/'group00-geometry-qa';src=t/'group00-source-t0';mods=[];records=[]
seeds=[2346,2569,2598,2634];b='QatlibOpenQuestions.OpenQuestions.MUB6.'
for n in seeds:
    mods.extend([b+f'PilotT0Seed{n}',b+f'PolarAtlasBatch.Seed{n}.Tables'])
    tr=json.loads((src/f'PilotT0Seed{n}.json').read_bytes())['entries']
    records+=tr
hdr='\n'.join('import '+s for s in mods)+'\nimport MUB6Joint.Mixed.PhysicalAffineCap\nimport Lean.Util.CollectAxioms\n\nset_option autoImplicit false\nset_option warningAsError true\nnamespace MUB6Joint.MixedFourier.AffineCaps\nopen QatlibOpenQuestions.MUB6.AtlasAffineTransfer QatlibOpenQuestions.MUB6.SeedAtlas\n\n'
rows=[]
for n,k,grp,dst,wind in records:
    mod=f'Shard{n}to{n+1}.row{n}cap{k}';cap=f'Polar.Generated.Seed{n}.caps {k}'
    rows.append(f'⟨({mod}, {cap}), {mod}_valid, by unfold NamesCap; decide +kernel⟩')
lines=['/-- All released same-corner transfers at the four pilot seeds, in original seed and cap order. -/',
       'noncomputable def verified : Fin 19 → {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=',
       '  !['+',\n    '.join(rows)+']','','/-- Every physical hit of the nineteen checked pilot caps satisfies the strict interior and exact winding equations. -/',
       'theorem interiors (i : Fin 19) {w : Fin 4 → ℝ}',
       '    (sphere : Real.sqrt (∑ j, w j ^ 2) = ((verified i).val.1.sourceChart.radius : ℝ))',
       '    (hit : (verified i).val.2.Hits ((verified i).val.1.sourceChart.radius : ℝ) w) :',
       '    ∃ u : Fin 4 → ℝ, Real.sqrt (∑ j, u j ^ 2) < ((verified i).val.1.targetChart.radius : ℝ) ∧',
       '      ∀ j, ((verified i).val.1.targetChart.center j : ℝ) + (∑ k, ((verified i).val.1.targetChart.frame j k : ℝ) * u k) =',
       '        ((verified i).val.1.sourceChart.center j : ℝ) + (∑ k, ((verified i).val.1.sourceChart.frame j k : ℝ) * w k) +',
       '          2 * Real.pi * ((verified i).val.1.winding j : ℝ) :=',
       '  physical_interior (verified i).property.1 (verified i).property.2 sphere hit','',
       '#print axioms interiors','run_cmd do','  for ax in ← Lean.collectAxioms '+chr(96)*2+'interiors do',
       '    unless #['+', '.join(chr(96)*2+v for v in ['propext','Classical.choice','Quot.sound'])+'].contains ax do',
       '      throwError "unexpected axiom {ax}"','end MUB6Joint.MixedFourier.AffineCaps','']
(src/'MUB6Joint/Mixed').mkdir(parents=True,exist_ok=True)
(src/'MUB6Joint/Mixed/Group00T0.lean').write_text(hdr+'\n'.join(lines))
shutil.copy2(t/'PhysicalAffineCap.lean',src/'MUB6Joint/Mixed/PhysicalAffineCap.lean')
todo=[b+'AtlasAffineTransferShards'];seen=set()
while todo:
    mod=todo.pop()
    if mod in seen:continue
    seen.add(mod);s=w/Path(*mod.split('.')).with_suffix('.lean');out=src/s.relative_to(w)
    out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(s,out)
    todo.extend(k[1] for line in s.read_text().splitlines() if (k:=re.match(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',line)))
while not (t/'pilot-c1-caps-repaired.exit').exists():time.sleep(8)
for f in src.rglob('*.lean'):
    dst=p/f.relative_to(src);dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():assert dst.read_bytes()==f.read_bytes(),dst
    else:shutil.copy2(f,dst)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'pilot-physical-t0.log').open('w') as f:
    rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00T0'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'pilot-physical-t0.exit').write_text(str(rc)+'\n')
sys.exit(rc)
