"""Retain the exact source scalar bounds for the four physical C1 computations."""
from pathlib import Path
import sys,json,hashlib
from fractions import Fraction
w,t,up=map(Path,sys.argv[1:4]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from capture_wholeball_scalar_bounds import replay
from capture_atlas_center_sides import rational
from export_wholeball_scalar_bounds import FIELDS
from export_fourier_seed_enclosures import rational as lean_rat
out=t/'group00-c1-scalars';out.mkdir(exist_ok=True);rows=[];problems=[]
for i in (2346,2569,2598,2634):
 try:report=replay(up,i)
 except (ValueError,ArithmeticError) as err:
    problems.append((i,str(err)));print('Source whole-ball check',i,str(err),flush=True);continue
 file=out/(str(i)+'.json');file.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
 values={k:Fraction.from_float(float.fromhex(report[f])) for k,f in [('r','r_hex'),('budget','n_hex')]}
 values.update({k:rational(report['intervals'][name][1]) for k,name in FIELDS.items()})
 rows.append((i,values));print(i,'q <',float(rational(report['intervals']['q'][1])),'original bound and budget',float(rational(report['intervals']['nrec'][1])),float(values['budget']),flush=True)
if problems:raise ValueError(problems)
lines=['import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall','import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace MUB6Joint.MixedFourier.Group00Scalars','open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall','open QatlibOpenQuestions.MUB6.FourierSeedReuse','']
for i,values in rows:
 lines += [f'/-- Original upper dyadics of the whole-ball correction for released seed {i}. -/',f'def bound{i} : Bounds where',*(f'  {k} := {lean_rat(v)}' for k,v in values.items()),'',f'/-- The scalar contraction inequalities close at the radius and the normal budget of the matching Fourier enclosure. -/',f'theorem checked{i} : bound{i}.passes = true ∧ bound{i}.r = Group00.seed{i}.radius ∧',f'    bound{i}.budget = Group00.seed{i}.normal := by decide +kernel','']
lines+=['run_cmd do','  for decl in #['+', '.join(chr(96)*2+'checked'+str(i) for i,_ in rows)+'] do','    for ax in ← Lean.collectAxioms decl do','      unless #['+', '.join(chr(96)*2+s for s in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','        throwError "unexpected axiom {ax}"','end MUB6Joint.MixedFourier.Group00Scalars','']
(out/'Group00Scalars.lean').write_text('\n'.join(lines))
