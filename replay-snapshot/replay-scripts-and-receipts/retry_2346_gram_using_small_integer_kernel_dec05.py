"""Keep exact 2346 spectral data and replay dot products without importing geometry."""
from fractions import Fraction
import re
import time

from continue_proofs_dec03 import build, t
from assemble_actual_sc175_upper_join import put

project = t/'group00-geometry-qa'
folder = project/'MUB6Joint/PilotBox'
specs = (
    ('ProjectedQJac2346','JacobianBinding2346','group00-2346-real-second-jacobian-interval-kernel',3),
    ('ProjectedQuartic2346','QuarticBinding2346','group00-2346-real-fourth-predictor-interval-kernel',39),
)


def once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b,1)


def stage(name, deviation):
    source = (folder/f'{name}.lean').read_text()
    raw = []
    matrices = {}
    for name_data in ('midpoint','complement','width'):
        pattern = rf'^private def {name_data}Data : Array \(Array Int\) := #\[\n(.*?\])\]$'
        match = re.search(pattern,source,re.M|re.S)
        assert match,name_data
        raw.append(match[0].removeprefix('private '))
        matrices[name_data] = [[int(n) for n in row.split(', ')]
                               for row in re.findall(r'#\[([^\]]+)\]',match[1])]
    n = len(matrices['width'][0])
    z,f,w = (matrices[k] for k in ('midpoint','complement','width'))
    assert all(len(a)==21 for a in (z,f,w))
    assert all(len(row)==n for row in z+w)
    assert all(len(row)==21 for row in f)
    nums = {k:int(v) for k,v in re.findall(r'^def (scale|widthScale|center|allowance) : [ℤℕ] := (\d+)$', source, re.M)}
    assert len(nums)==4 and nums['scale']>0 and nums['widthScale']>0
    assert all(abs(sum(x*y for x,y in zip(z[i],z[j],strict=True))
                 + sum(x*y for x,y in zip(f[i],f[j],strict=True))
                 - (nums['center']**2 if i==j else 0)) <= nums['allowance']
               for i in range(21) for j in range(21))
    assert Fraction(sum(x*x for row in w for x in row),nums['widthScale']**2) <= Fraction(deviation,65536)**2

    proof_name = name+'SmallKernel'
    core = f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.{proof_name}

/-- The published tensor dimensions and the unchanged integer scales. -/
def columns : Nat := {n}
def scale : Int := {nums['scale']}
def widthScale : Int := {nums['widthScale']}
def center : Int := {nums['center']}
def allowance : Nat := {nums['allowance']}

"""+'\n\n'.join(raw)+"""

/-- The exact value of a published integer table at its original indices. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int :=
  ((data[i]?).getD #[])[j]?.getD 0

/-- The Gram defect with the same positive semidefinite complement factor. -/
def defect (i j : Fin 21) : Int :=
  (List.ofFn fun k : Fin columns => entry midpointData i k * entry midpointData j k).sum
  + (List.ofFn fun k : Fin 21 => entry complementData i k * entry complementData j k).sum
  - (if i = j then center^2 else 0)

/-- Sum the exact perturbation widths without the geometric imports. -/
def mass : Int :=
  (List.ofFn fun i : Fin 21 =>
    (List.ofFn fun j : Fin columns => (entry widthData i j)^2).sum).sum

"""
    for i in range(21):
        core += f"""private theorem row{i:02} : ∀ j : Fin 21, (defect {i} j).natAbs ≤ allowance := by
  decide +kernel

"""
    core += f"""/-- The squared Frobenius bound with exact integer denominators cleared. -/
theorem mass_checked : mass * (65536 : Int)^2 ≤ (widthScale * {deviation})^2 := by
  decide +kernel

#print axioms mass_checked

end MUB6Joint.PilotBox.{proof_name}
"""
    core = core.replace('private theorem row','theorem row')
    put(folder/f'{proof_name}.lean',core.encode())

    follow = source
    for decl in ('scale','widthScale','center','allowance'):
        follow = re.sub(rf'^def {decl} : ([ℤℕ]) := \d+$',
                        rf'abbrev {decl} : \1 := {proof_name}.{decl}',follow,flags=re.M)
    for raw_def in raw:
        follow = once(follow,'private '+raw_def,'')
    for field in ('midpoint','complement','width'):
        follow = once(follow,f'((({field}Data[i.val]?).getD #[])[j.val]?.getD 0)',
                      f'{proof_name}.entry {proof_name}.{field}Data i j') if f'((({field}Data' in follow else once(
            follow,f'(({field}Data[i.val]?).getD #[])[j.val]?.getD 0',
            f'{proof_name}.entry {proof_name}.{field}Data i j')
    start = 'import MUB6Joint.PilotBox.SpectralBox'
    follow=once(follow,start,start+f'\nimport MUB6Joint.PilotBox.{proof_name}\nimport Mathlib.Tactic.Ring')
    follows = ['  intro i j','  have agree : '+proof_name+'.defect i j = defect midpoint complement center i j := by',
               '    simp only ['+proof_name+'.defect, defect, List.sum_ofFn, midpoint, complement, Matrix.of_apply]',
               '  rw [← agree]', '  fin_cases i']
    follows += [f'  · exact {proof_name}.row{i:02} j' for i in range(21)]
    follow = once(follow,'  intro i\n  fin_cases i <;> decide +kernel','\n'.join(follows))
    old=f'theorem mass_le : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ ({deviation} / 65536)^2 := by\n  decide +kernel'
    new=f"""theorem mass_le : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ ({deviation} / 65536)^2 := by
  let total : ℤ := ∑ i, ∑ j, (width i j)^2
  have agree : {proof_name}.mass = total := by
    simp only [{proof_name}.mass, total, List.sum_ofFn, width, Matrix.of_apply]
  have checked : total * (65536 : ℤ)^2 ≤ (widthScale * {deviation})^2 := by
    simpa only [agree] using {proof_name}.mass_checked
  have rational : (total : ℚ) * (65536 : ℚ)^2 ≤ ((widthScale : ℚ) * {deviation})^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < widthScale := by
    exact_mod_cast (show (0 : ℤ) < widthScale by decide +kernel)
  change (total : ℚ) / (widthScale : ℚ)^2 ≤ ({deviation} / 65536)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((widthScale : ℚ) * {deviation})^2 / (65536 : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr rational
    _ = ({deviation} / 65536)^2 * (widthScale : ℚ)^2 := by ring
"""
    follow=once(follow,old,new.rstrip())
    candidate=t/f'{name}-with-small-kernel.lean'
    put(candidate,follow.encode())
    return proof_name,candidate


def retry(spec):
    module, binding, old, deviation = spec
    core, stage_file = stage(module,deviation)
    marker, log = (t/(old+ext) for ext in ('.exit','.log'))
    while not(marker.is_file() and log.is_file() and marker.stat().st_mtime_ns>=log.stat().st_mtime_ns):
        time.sleep(25)
    if marker.read_text().strip()=='0':
        return
    message=log.read_text()
    assert 'excessive memory consumption' in message or 'code 137' in message or 'oom' in message.lower(), log
    build('2346-small-integer-spectral-'+module,project,['MUB6Joint.PilotBox.'+core],4)
    dest=folder/f'{module}.lean'
    put(t/f'{module}-original-full-kernel.lean',dest.read_bytes())
    dest.write_bytes(stage_file.read_bytes())
    build(old,project,['MUB6Joint.PilotBox.'+binding],8)


if __name__ == '__main__':
    import sys
    retry(specs[int(sys.argv[1])])
