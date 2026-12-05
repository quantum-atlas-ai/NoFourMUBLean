from pathlib import Path
import json,re
from continue_proofs_dec03 import t,w,q,build,done
root=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
name='FourierPilotPhysicalCenters'
f=t/'group00-complex-completion'/(name+'.lean');s=f.read_text().split('\nsection\nopen Trig.Record',1)[0].rstrip()+'\n'
ids=(2346,2569,2598,2634);audits=[]
for n in ids:
    leaf=f'center{n}'; audits.append(leaf)
    s+=f'''
section
open Trig.Record{n}

/-- The two published roots at seed {n} give an entrywise flat six-by-six physical matrix on its original corner. -/
theorem {leaf} : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  at_center (θ' := verticalTheta) (by funext i; fin_cases i <;> rfl)
    horizontal_oriented_root.exists vertical_oriented_root.exists

end
'''
s+='\n'+'\n'.join('#print axioms '+d for d in audits)+'\nrun_cmd do\n  for decl in #['+', '.join('``'+d for d in audits)+'] do\n    for ax in ← Lean.collectAxioms decl do\n      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"\n\nend QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot\n'
f.write_text(s)
assert done('pilot-actual-centers')
for n in ids:
    rel=root/'CenterAtlasBatch'/f'Record{n}.lean';dest=q/rel;dest.parent.mkdir(exist_ok=True,parents=True)
    if dest.exists():assert dest.read_bytes()==(w/rel).read_bytes()
    else:dest.write_bytes((w/rel).read_bytes())
    s=(w/rel).read_text();a=re.search(r'^def horizontalTheta .+ := !\[(.+)\]$',s,re.M)[1].split(', ');b=re.search(r'^def verticalTheta .+ := !\[(.+)\]$',s,re.M)[1].split(', ');assert [a[i] for i in (0,2,1,3)]==b
dest=q/root/f.name
if dest.exists():assert dest.read_bytes()==f.read_bytes()
else:dest.write_bytes(f.read_bytes())
build('fourier-four-physical-center-completions',q,['QatlibOpenQuestions.OpenQuestions.MUB6.'+name],6)
