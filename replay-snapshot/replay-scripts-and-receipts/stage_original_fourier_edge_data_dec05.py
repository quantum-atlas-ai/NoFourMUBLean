"""Bind the F6-012 parameter matrix and phase enclosure to the released dyadic record."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import gzip
import json
import subprocess

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import t


repo = t.parent/'mub6-fourier-sc175-20261204'
source = repo/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz'
original = '827b48379bf52fc0272654afe54f682f7eb77036'
pinned = t.parent/'mub6-intake-20261201/no-four'


def rational(s):
    value = Fraction.from_float(float.fromhex(s))
    if value.denominator==1:
        return str(value.numerator)
    return f'({value.numerator}/{value.denominator})'


def vector(items):
    return '!['+', '.join(items)+']'


def matrix(rows):
    return 'Matrix.of '+vector(vector(row) for row in rows)


def stage():
    data=source.read_bytes()
    assert data==subprocess.check_output([
        'git','-C',pinned,'show',original+':proof/seed_atlas/results/seed_atlas_certificate.json.gz'])
    assert sha256(data).hexdigest()=='33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf'
    edge,=json.loads(gzip.decompress(data))['edge']
    assert edge['chart']=='F6-012' and edge['exclusion']=='X'
    assert all(rational(v)=='0' for v in edge['q0'])
    chart=list(map(rational,edge['Mth']))
    p=list(map(rational,edge['P']))
    u=list(map(rational,edge['U']))
    assert [len(chart),len(p),len(u)]==[16,36,144]
    lines = ['''module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! The exact phase and parameter enclosure of the published F6-012 edge ball.
oq_supports: mub6
-/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace QatlibOpenQuestions.MUB6.FourierEdgeData
''']
    for name,text in (
        ('center','The center of the original dephased phase enclosure'),
        ('frame','The original dyadic frame for the dephased phase enclosure'),
        ('parameters','The original map from normalized coordinates to the F6-012 parameters'),
    ):
        lines.append(f'/-- {text}. -/\n')
        if name=='center':
            lines.append('def center : Matrix (Fin 6) (Fin 6) ℚ :=\n  '+
                         matrix(p[i:i+6] for i in range(0,36,6))+'\n\n')
        elif name=='frame':
            columns=[matrix([[u[4*(6*a+b)+k] for b in range(6)] for a in range(6)]) for k in range(4)]
            lines.append('def frame : Fin 4 → Matrix (Fin 6) (Fin 6) ℚ :=\n  !['+
                         ',\n    '.join(columns)+']\n\n')
        else:
            lines.append('def parameters : Matrix (Fin 4) (Fin 4) ℚ :=\n  '+
                         matrix(chart[i:i+4] for i in range(0,16,4))+'\n\n')

    for name,description,value in (
        ('radius','The original parameter radius',edge['r']),
        ('normal','The original phase enclosure remainder',edge['n']),
        ('xRadius','The radius for the original X-neighborhood containment',edge['x_radius']),
        ('graphRadius','The outer graph radius',edge['graph']['R']),
        ('graphSigma','The lower derivative bound used by the graph',edge['graph']['sigma']),
    ):
        lines.append(f'/-- {description}. -/\ndef {name} : ℚ := {rational(value)}\n\n')

    lines.append('''/-- The original parameter frame is nonsingular over the rationals. -/
theorem parameters_det : parameters.det ≠ 0 := by decide +kernel

/-- The original parameter frame is nonsingular over the physical real phase space. -/
theorem parameters_real : IsUnit (((Rat.castHom ℝ).mapMatrix parameters).det) := by
  rw [isUnit_iff_ne_zero, ← (Rat.castHom ℝ).map_det parameters]
  change (parameters.det : ℝ) ≠ 0
  exact_mod_cast parameters_det

/-- The X radius fits the verified Fourier exclusion radius and lies inside the graph chart. -/
theorem radii : 0 < xRadius ∧ xRadius ≤ 7/40 ∧ xRadius < graphRadius := by decide +kernel

/-- A squared Frobenius upper bound on the original four-column phase frame. -/
theorem frame_mass :
    (∑ k : Fin 4, ∑ a : Fin 6, ∑ b : Fin 6, (frame k a b)^2) ≤ 25 := by decide +kernel

#print axioms parameters_real
#print axioms radii
#print axioms frame_mass
run_cmd do
  for decl in #[``parameters_real, ``radii, ``frame_mass] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeData
''')
    target=repo/'QatlibOpenQuestions/OpenQuestions/MUB6/FourierEdgeData.lean'
    body=''.join(lines).encode()
    put(target,body)
    receipt={'published_commit':original,'atlas_sha256':sha256(data).hexdigest(),
             'source_sha256':sha256(body).hexdigest(),'frame_entries':len(u),'parameter_entries':len(chart)}
    put(t/'original-fourier-edge-data-binding.json',(json.dumps(receipt,indent=2)+'\n').encode())
    print(receipt,flush=True)


if __name__=='__main__':
    stage()
