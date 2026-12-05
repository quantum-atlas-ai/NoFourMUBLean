"""Replay unchanged spectral data with single-pass integer row products."""
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import build, t

project = t/'group00-geometry-qa'
folder = project/'MUB6Joint/PilotBox'
prefix = 'MUB6Joint.PilotBox.'
allowed = (('ProjectedQJac2346', 3), ('ProjectedQuartic2346', 39))


def put(path, source):
    if not path.exists() or path.read_text() != source:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)


def stage(name, deviation):
    old_name = name+'SmallKernel'
    new_name = name+'LinearKernel'
    namespace = prefix+new_name
    source = (folder/f'{old_name}.lean').read_text()
    qualifier = 'IntegerSpectralLists.'
    header, _, tail = source.partition('/-- The exact value of a published integer table at its original indices. -/')
    assert tail and f'namespace {prefix}{old_name}' in header
    header = header.replace(old_name,new_name).replace('import Lean.Elab.Command',
        f'import {prefix}IntegerSpectralLists\nimport Lean.Elab.Command')
    data = header + '''/-- One row of a published integer table. -/
def row (data : Array (Array Int)) (i : Nat) : Array Int := data[i]?.getD #[]

/-- The exact value of a published integer table at its original indices. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int := (row data i)[j]?.getD 0

/-- The unscaled Gram defect computed with two linear passes over its rows. -/
def fastDefect (i j : Fin 21) : Int :=
  IntegerSpectralLists.dot (row midpointData i) (row midpointData j) +
  IntegerSpectralLists.dot (row complementData i) (row complementData j) -
  (if i = j then center^2 else 0)

/-- Squared width sum computed without indexed access into the wide rows. -/
def fastMass : Int :=
  (List.ofFn fun i : Fin 21 => ((row widthData i).toList.map fun x => x^2).sum).sum

end ''' + namespace + '\n'
    put(folder/f'{new_name}Data.lean',data)
    rows = []
    for start in range(0, 21, 3):
        part = new_name+f'Rows{start:02}'
        body = f'''import {namespace}Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace {namespace}
'''
        for i in range(start, start+3):
            body += f'''/-- Every entry of the original Gram defect row is within the allowance. -/
theorem fastRow{i:02} : ∀ j : Fin 21, (fastDefect {i} j).natAbs ≤ allowance := by
  decide +kernel

'''
        body += f'end {namespace}\n'
        put(folder/f'{part}.lean',body)
        rows.append(prefix+part)

    audit = ''.join(f'import {m}\n' for m in rows)
    audit += f'''
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace {namespace}

/-- The original indexed Gram defect. -/
def defect (i j : Fin 21) : Int :=
  (List.ofFn fun k : Fin columns => entry midpointData i k * entry midpointData j k).sum
  + (List.ofFn fun k : Fin 21 => entry complementData i k * entry complementData j k).sum
  - (if i = j then center^2 else 0)

private theorem midpoint_size : ∀ i : Fin 21, (row midpointData i).size = columns := by
  decide +kernel

private theorem complement_size : ∀ i : Fin 21, (row complementData i).size = 21 := by
  decide +kernel

private theorem width_size : ∀ i : Fin 21, (row widthData i).size = columns := by
  decide +kernel

private theorem defect_eq (i j : Fin 21) : fastDefect i j = defect i j := by
  unfold fastDefect defect entry
  rw [IntegerSpectralLists.dot_eq _ _ (midpoint_size i) (midpoint_size j),
    IntegerSpectralLists.dot_eq _ _ (complement_size i) (complement_size j)]

/-- The sum of the squares of the original indexed widths. -/
def mass : Int :=
  (List.ofFn fun i : Fin 21 =>
    (List.ofFn fun j : Fin columns => (entry widthData i j)^2).sum).sum

private theorem mass_eq : fastMass = mass := by
  unfold fastMass mass entry
  exact congrArg (fun f : Fin 21 → Int => (List.ofFn f).sum)
    (funext fun i => IntegerSpectralLists.squares_eq (row widthData i) (width_size i))

/-- The exact squared width budget with integer denominators cleared. -/
theorem mass_checked : mass * (65536 : Int)^2 ≤ (widthScale * {deviation})^2 := by
  rw [← mass_eq]
  decide +kernel

'''
    for i in range(21):
        audit += f'''/-- Checked integer Gram-defect bound at row {i}. -/
theorem row{i:02} (j : Fin 21) : (defect {i} j).natAbs ≤ allowance := by
  rw [← defect_eq]
  exact fastRow{i:02} j

'''
    audit += f'''#print axioms mass_checked
#print axioms row00

run_cmd do
  for decl in #[``mass_checked, {', '.join('``row'+str(i).zfill(2) for i in range(21))}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {namespace}
'''
    put(folder/f'{new_name}.lean',audit)

    original = (t/f'{name}-with-small-kernel.lean').read_text()
    projection = original.replace(old_name, new_name)
    projection = projection.replace(f'import {prefix}{new_name}', f'import {prefix}{new_name}')
    projection = re.sub(rf'\b{name}\b', name+'Linear', projection)
    put(folder/f'{name}Linear.lean',projection)
    return rows, namespace, prefix+name+'Linear'


if __name__ == '__main__':
    case=int(sys.argv[1])
    rows, namespace, target = stage(*allowed[case])
    build(f'2346-fast-spectral-row-pilot-{case}',project,rows[:1],4)
    build(f'2346-fast-spectral-integer-certificate-{case}',project,[namespace],6)
    build(f'2346-fast-spectral-operator-{case}',project,[target],6)
