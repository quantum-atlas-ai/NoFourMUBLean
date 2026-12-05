"""Stage kernel checks of the exact, source-bound F6-012 center jets."""
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import t
from assemble_actual_sc175_upper_join import put

project = t.parent/'mub6-fourier-sc175-20261204'
root = Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierEdgeJets')
module = '.'.join(root.parts)
namespace = 'QatlibOpenQuestions.MUB6.FourierEdgeJets'


def vector(items):
    return '!['+', '.join(items)+']'


def rational(s):
    return f'({s})' if '/' in s else s


def dyadic_rows(rows):
    return vector(vector(rational(k) for k in row) for row in rows)


def sparse(rows):
    return vector('['+', '.join(f'({i}, {rational(str(a))})' for i,a in row)+']' for row in rows)


def stage():
    witness = json.loads((t/'fourier-edge-exact-augmented-jets-with-lift-dec05.json').read_bytes())
    data = (f"""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeData
public import Mathlib.Data.Fin.VecNotation

/-! The original F6-012 phase predictor's exact center jets.
oq_supports: mub6
-/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000

namespace {namespace}

/-- The actual phase predictor's linear jet. -/
def linear : Fin 36 → Fin 4 → ℚ :=
  {dyadic_rows(witness['parameter_U'])}

/-- The actual phase predictor's quadratic jet divided by the positive square root of three. -/
def quadratic : Fin 36 → Fin 16 → ℚ :=
  {dyadic_rows(witness['quadratic_H2_scaled_by_sqrt3'])}

/-- Each original Gram term reads a row difference. Each side signature term reads its signed phase sum. -/
def modes : Fin 114 → List (Fin 36 × ℚ) :=
  {sparse(witness['normalized_exponential_arguments'])}

/-- Center Jacobian multipliers, after extracting the square root of three from the real Gram coordinates. -/
def firstWeights : Fin 31 → List (Fin 114 × ℚ) :=
  {sparse(witness['normalized_first_coefficients'])}

/-- Negated second derivative weights, after extracting the square root of three from the imaginary coordinates. -/
def secondWeights : Fin 31 → List (Fin 114 × ℚ) :=
  {sparse(witness['normalized_second_coefficients'])}

/-- Evaluate one exponential argument on a single predictor column. -/
def modeAt {{n : ℕ}} (T : Fin 36 → Fin n → ℚ) (f : Fin 114) (i : Fin n) : ℚ :=
  ((modes f).map (fun p => p.2 * T p.1 i)).sum

/-- The product of the two linear arguments in a quadratic tensor column. -/
def productAt (f : Fin 114) (k : Fin 16) : ℚ :=
  modeAt linear f ⟨k.val / 4, by omega⟩ *
    modeAt linear f ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The linearized equation includes minus one-half of the original fourth parameter on the signature row. -/
def LinearCheck (j : Fin 31) : Prop :=
  ∀ a, ((firstWeights j).map (fun p => p.2 * modeAt linear p.1 a)).sum =
    if j.val = 30 then -FourierEdgeData.parameters 3 a / 2 else 0

/-- The phase Hessian cancels the full augmented quadratic residual. -/
def QuadCheck (j : Fin 31) : Prop :=
  ∀ a, (if j.val < 15 then 3 else 1) *
      ((firstWeights j).map (fun p => p.2 * modeAt quadratic p.1 a)).sum =
    ((secondWeights j).map (fun p => p.2 * productAt p.1 a)).sum

instance (j : Fin 31) : Decidable (LinearCheck j) := by
  unfold LinearCheck
  infer_instance

instance (j : Fin 31) : Decidable (QuadCheck j) := by
  unfold QuadCheck
  infer_instance

end {namespace}
""")
    files = {'Data':data}
    declarations = []
    for pos in range(0,31,4):
        text = f"""module

public import {module}.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows {pos} through {min(pos+3,30)}.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace {namespace}

"""
        names = []
        for j in range(pos,min(pos+4,31)):
            text += f"""/-- The phase velocity gives precisely the original right-hand side in row {j}. -/
theorem lin{j:02} : LinearCheck {j} := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row {j}. -/
theorem quad{j:02} : QuadCheck {j} := by decide +kernel

"""
            names.extend((f'lin{j:02}',f'quad{j:02}'))
        text += '\n'.join('#print axioms '+name for name in names)+'\n'
        quoted = ', '.join('``'+k for k in names)
        text += f"""run_cmd do
  for decl in #[{quoted}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {namespace}
"""
        label=f'Part{pos//4:02}'
        files[label]=text
        declarations.append(label)
    # Refine the finite index by cases without asking the kernel to recompute either table.
    imports='\n'.join(f'public import {module}.{part}' for part in declarations)
    common = f"""module

{imports}
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! All original augmented equations are compatible with the exact first two Fourier jets.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true

namespace {namespace}

/-- All 31 linearized equations agree with the specified chart. -/
theorem first : ∀ j, LinearCheck j := by
  intro j
  fin_cases j
"""
    common+=''.join(f'  · exact lin{j:02}\n' for j in range(31))
    common+="""
/-- All 31 quadratic coefficients vanish along the original predictor. -/
theorem second : ∀ j, QuadCheck j := by
  intro j
  fin_cases j
"""
    common+=''.join(f'  · exact quad{j:02}\n' for j in range(31))
    common+=f"""
#print axioms first
#print axioms second
run_cmd do
  for decl in #[``first, ``second] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {namespace}
"""
    files['All']=common
    for short,body in files.items():
        put(project/root/f'{short}.lean',body.encode())
    print({k:sha256(v.encode()).hexdigest() for k,v in files.items()},flush=True)


if __name__=='__main__':
    stage()
