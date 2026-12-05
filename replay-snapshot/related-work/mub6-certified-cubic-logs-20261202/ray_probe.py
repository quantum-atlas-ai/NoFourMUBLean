from pathlib import Path
p=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
s=['''module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Polynomial
''']
prefix='QatlibOpenQuestions.MUB6.SeedAtlas.'
def piece(f,ns,before,after,opens=''):
 t=(p/f'SeedAtlas{f}.lean').read_text()
 s.extend([f'namespace {prefix}{ns}', opens, t[t.index(before):t.index(after,t.index(before))], f'end {prefix}{ns}'])
piece('RowPairs','StoredJacobian','abbrev I6','theorem different_rows')
piece('PredictorCoordinates','ProjectedPredictor','abbrev Coefficients','end Qatlib','open StoredJacobian')
piece('PredictorJets','PredictorJets','noncomputable def coeff','theorem recurrence')
piece('PredictorJets','PredictorJets','noncomputable def term','theorem derivative_term')
piece('PredictorJets','PredictorJets','noncomputable def row','/-- The same six weighted')
piece('ProjectedPredictor','ProjectedPredictor','noncomputable def coordinate','theorem coordinate_deriv','open StoredJacobian PredictorJets')
piece('PhysicalNormalMap','PhysicalNormalMap','abbrev Parameters','theorem joint_smooth','open StoredJacobian ProjectedPredictor')
t=(p/'SeedAtlasProjectedRay.lean').read_text()
s.append(t[t.index('namespace Qatlib'):])
Path('.lake/mub6-ray-probe/Ray.lean').write_text('\n'.join(s))
