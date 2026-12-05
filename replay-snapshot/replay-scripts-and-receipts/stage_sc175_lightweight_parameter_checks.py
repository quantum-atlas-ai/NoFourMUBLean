"""Check closed SC175 parameter inequalities in the lightweight replay package."""
import json
from pathlib import Path
import re
import tomllib
from continue_proofs_dec03 import build, t

numbers = t / 'sc175-light-qa'
base = t / 'sc175-native-shared-geometry'
upper = t / 'sc175-upper-shared-geometry'
inputs = t / 'sc175-literal-param-sources'
module = 'KernelAtlas.SC175Replay.LiteralParams'
target = Path(*module.split('.')).with_suffix('.lean')
ns = 'NoFourMUBs.KernelAtlas.X.SC175'
opts = '''set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0
'''


def write(path, text):
    if path.exists():
        assert path.read_text() == text, path
    else:
        path.write_text(text)


def audit(names):
    tick = chr(96) * 2
    targets = ', '.join(tick + name for name in names)
    axioms = ', '.join(tick + ax for ax in ['propext','Classical.choice','Quot.sound'])
    return '\n'.join('#print axioms ' + name for name in names) + f'''
run_cmd do
  for decl in [{targets}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[{axioms}].contains ax do throwError "unexpected axiom {{ax}}"
'''


def prepare():
    scalar = (inputs/'Scalars.lean').read_text()
    defs = re.findall(r'^theorem (\w+) :.*?\n  change (.*?)\n  decide \+kernel', scalar, re.S | re.M)
    assert len(defs) == 2
    for i in range(4):
        level = (inputs/f'Level{i}.lean').read_text()
        goal = re.search(r'^  change\n(.*?)\n  decide \+kernel', level, re.S | re.M)
        assert goal
        defs.append((f'level{i}', goal[1]))
    table = (inputs/'Columns.lean').read_text()
    raw = re.findall(r'^private theorem col(\d+) .*?\n  change (.*)\n  decide \+kernel', table, re.M)
    assert len(raw) == 4
    for i, goal in raw:
        fixed = re.sub(r'\|([^|]+)\|', r'(Rat.abs (\1))', goal)
        defs.append((f'col{i}', fixed))
    decls = '\n\n'.join(
        f'/-- Check a closed rational proposition from the original SC175 parameters. -/\ntheorem {name} :\n  {goal} := by\n  decide +kernel'
        for name, goal in defs
    )
    write(numbers / target, 'import Init.Data.Rat.Basic\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n' + opts
          + f'\nlocal notation "ℚ" => Rat\n\nnamespace {ns}.AuditLiteral\n\n'
          + decls + '\n\n' + audit([name for name,_ in defs]) + f'\nend {ns}.AuditLiteral\n')

    theorem = scalar[scalar.index('/-- Scalar inequalities'):scalar.index('\nend ')]
    theorem = re.sub(r'(theorem (\w+) :(?:(?!/--).)*?\n  )decide \+kernel',
                     r'\1exact AuditLiteral.\2', theorem, flags=re.S)
    assert theorem.count('exact AuditLiteral.') == 2
    rows = table[table.index('private def column'):table.index('\nend ')]
    rows = re.sub(r'(private theorem (col\d+) .*?\n  )decide \+kernel',
                   r'\1simpa only [rat_abs_eq] using AuditLiteral.\2', rows, flags=re.S)
    assert rows.count('simpa only [rat_abs_eq] using AuditLiteral.') == 4
    rows = 'private theorem rat_abs_eq (a : ℚ) : Rat.abs a = |a| := by\n  unfold Rat.abs\n  split\n  next nonnegative => exact (abs_of_nonneg nonnegative).symm\n  next negative => exact (abs_of_neg (lt_of_not_ge negative)).symm\n\n' + rows
    tails = '\n'.join(
        f'private theorem level{i} : T2LevelOK cfg pq t2cfg tq2 {i} := AuditLiteral.level{i}' for i in range(4)
    )
    assemble = '''/-- Check the exact tangent parameters used by the published SC175 geometry. -/
theorem checked : T2ParOK cfg pq t2cfg tq2 :=
  ⟨scalar_bounds.1, scalar_bounds.2.1, scalar_bounds.2.2.1, scalar_bounds.2.2.2.1,
    scalar_bounds.2.2.2.2, columns, level0, level1, level2, level3⟩
'''
    imports = f'import {module}\nimport KernelAtlas.X.SC175.T2Data\nimport KernelAtlas.Tangent2S\nimport Lean.Util.CollectAxioms\n\n'
    final = imports + opts + f'\nnamespace {ns}.BoundLiteralParams\nopen Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas\n\n' \
        + theorem + '\n\n' + rows + '\n\n' + tails + '\n\n' + assemble + '\n' + audit(['checked']) \
        + f'\nend {ns}.BoundLiteralParams\n'
    for p in (base, upper):
        write(p/'SC175Consumer/BoundLiteralParams.lean', final)
    for filename in ('sc175-shared-core.toml','sc175-owned.toml'):
        p = numbers / filename
        text = p.read_text()
        original, = tomllib.loads(text)['lean_lib']
        updated = text
        for key in ('roots', 'globs'):
            items = original[key]
            if module not in items:
                updated, replaced = re.subn(rf'^{key} = \[[^\n]*\]$', key + ' = ' + json.dumps(sorted(items+[module])),
                                           updated, flags=re.M)
                assert replaced == 1
        if text != updated:
            pending = p.with_suffix('.next')
            pending.write_text(updated)
            pending.replace(p)


if __name__ == '__main__':
    prepare()
    build('sc175-lightweight-kernel-original-parameter-inequalities', numbers, [module], 2)
    build('sc175-bind-light-parameter-inequalities-to-original-tangent', base, ['SC175Consumer.BoundLiteralParams'], 4)
