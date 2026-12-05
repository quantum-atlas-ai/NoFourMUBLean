from pathlib import Path
from continue_proofs_dec03 import t,w,build
qa=t/'group00-geometry-qa';stage=t/'four-center-rectangles';base='MUB6Joint.MixedFourier.Group00Scalars'
s='''import MUB6Joint.Mixed.Group00FrameBound
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Group00Scalars
open QatlibOpenQuestions.MUB6.SeedAtlas
open WholeBall QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Allocate part of the unused stored-envelope margin to a 36-entry center lift and the tangent frame. -/
def calibrated (b : Bounds) : Bounds := { b with gapP := 1/2^18, gapU := 1/1024 }

private theorem margin {b : Bounds} (original : b.passes = true)
    (slack : (calibrated b).error < b.budget) : (calibrated b).passes = true := by
  rw [Bounds.passes, decide_eq_true_eq] at original ⊢
  exact ⟨original.1,original.2.1,original.2.2.1,original.2.2.2.1,original.2.2.2.2.1,slack⟩

'''
names=[]
for n in (2346,2569,2598,2634):
    names.append('margin'+str(n));s+=f'''/-- The original normal budget and radius of seed {n} admit these outward center and tangent errors. -/
theorem margin{n} : (calibrated bound{n}).passes = true ∧
    (calibrated bound{n}).r = Group00.seed{n}.radius ∧
    (calibrated bound{n}).budget = Group00.seed{n}.normal :=
  ⟨margin checked{n}.1 (by norm_num [calibrated, Bounds.error, Bounds.direct, bound{n}]),
    checked{n}.2.1, checked{n}.2.2⟩

'''
s+='\n'.join('#print axioms '+n for n in names)+'\nrun_cmd do\n  for decl in #['+', '.join('``'+n for n in names)+'] do\n    for ax in ← Lean.collectAxioms decl do\n      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"\nend '+base+'\n'
for f in (stage/'Margins.lean',qa/'MUB6Joint/PilotBox/Margins.lean'):
    f.parent.mkdir(exist_ok=True,parents=True)
    if not f.exists() or f.read_text()!=s:f.write_text(s)
build('four-original-outward-phase-margins',qa,['MUB6Joint.PilotBox.Margins'],6)
