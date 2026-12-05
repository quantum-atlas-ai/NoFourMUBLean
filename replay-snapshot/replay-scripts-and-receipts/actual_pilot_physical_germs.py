from pathlib import Path
import re,time
from continue_proofs_dec03 import t,w,q,build,done
st=t/'group00-complex-completion';qa=t/'group00-geometry-qa';f=st/'Group00PhysicalGerms.lean'
s=f.read_text().split('\nsection\nopen Trig.Record',1)[0].rstrip()+'\n';decls=[]
for i in (2346,2569,2598,2634):
    name='physical'+str(i);decls.append(name)
    s+=f'''
section
open Trig.Record{i}

/-- An exact complex Hadamard germ through the original horizontal and vertical root boxes at seed {i}. -/
theorem {name} : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal{i} vertical{i}

end
'''
s+='\n'+'\n'.join('#print axioms '+d for d in decls)+'\nrun_cmd do\n  for decl in #['+', '.join('``'+d for d in decls)+'] do\n    for ax in ← Lean.collectAxioms decl do\n      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"\n\nend MUB6Joint.MixedFourier.PilotGerms\n'
f.write_text(s)
while not done('fourier-four-physical-center-completions') or not done('pilot-analytic-centers'):time.sleep(20)
names=['QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters','QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure'];seen=set()
while names:
    n=names.pop()
    if n in seen:continue
    seen.add(n);r=Path(*n.split('.')).with_suffix('.lean');dest=qa/r
    # The local QA package already owns the public, checked germ lemma and its original operands.
    if not dest.exists():
        src=(q/r) if (q/r).is_file() else w/r
        dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(src.read_bytes())
    names+=re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',dest.read_text(),re.M)
dest=qa/'MUB6Joint/Mixed'/f.name
if dest.exists():assert dest.read_bytes()==f.read_bytes()
else:dest.write_bytes(f.read_bytes())
build('fourier-four-physical-source-germs',qa,['MUB6Joint.Mixed.Group00PhysicalGerms'],8)
