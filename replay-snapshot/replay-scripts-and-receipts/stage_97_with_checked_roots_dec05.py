"""Check all published Fourier placements and their use by the global coverage theorem."""
from hashlib import sha256
import json
from pathlib import Path

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import pending
from continue_proofs_dec03 import build
from retain_ordered_fourier_stage import checked_inputs, read_audit


mixed = Path('MUB6Joint/Mixed')
package = 'QatlibOpenQuestions.OpenQuestions.MUB6'
placement = 'MUB6Joint.Mixed.Placed97FromRootChecks'
coverage = 'MUB6Joint.Mixed.Coverage97FromRootChecks'
group00 = 'MUB6Joint.Mixed.Group00FromCheckedRoots'


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new, 1)


def stage():
    record = json.loads((pending/'source-bindings.json').read_bytes())
    assert len(set(record['original_indices'])) == 97
    assert record['original_indices'][:4] == [2346,2569,2598,2634]
    for name, digest in record['sources'].items():
        path = Path(name)
        if path.parts[0] == 'MUB6Joint' and '/ChartRows/' not in name:
            continue
        data = (pending/path).read_bytes()
        assert sha256(data).hexdigest() == digest, name
        put((JOINT if path.parts[0] == 'MUB6Joint' else NEW)/path, data)
    path = mixed/'Direct97FromRoots.lean'
    text = (pending/path).read_text()
    text = replace_once(text, 'import MUB6Joint.Mixed.FourPlacedFromAllRoots',
                        f'import {group00}')
    text = text.replace('SourceTube.Complete', 'SourceTube.Published')
    text = replace_once(text, 'open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas\n', 'open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas\nopen NoFourMUBs.StageC NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175\n')
    text = replace_once(text, '/-- Unconditional quartet exclusion on the 97 original affine domains at the exact published radii. -/',
                        '/-- The 97 original affine domains inherit quartet exclusion from the published SC175 root checks. -/')
    text = replace_once(text, 'theorem all_exclude (i :', 'theorem all_exclude (roots : RootChecks) (i :')
    text = replace_once(text, '  quartet_excluded _ (original_placement i)',
                        '  exclude_placed (UpperPairs.quartet_of_cover AuditCover.parameter_check\n'
                        '    (AuditCover.covered_at_bars roots)) _ (original_placement i)')
    text = replace_once(text, '#print axioms all_exclude', '#print axioms original_placement\n#print axioms all_exclude')
    text = replace_once(text, '  for ax in ← Lean.collectAxioms ``all_exclude do\n'
                             '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
                        '  for decl in [``same_entries, ``original_placement, ``all_exclude] do\n'
                        '    for ax in ← Lean.collectAxioms decl do\n'
                        '      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do\n'
                        '        throwError "{decl} uses {ax}"')
    output = mixed/'Placed97FromRootChecks.lean'
    put(JOINT/output,text.encode())

    text = (pending/mixed/'Direct97Coverage.lean').read_text()
    text = replace_once(text, 'import MUB6Joint.Mixed.Direct97FromRoots', f'import {placement}')
    text = text.replace('MixedFourier.Direct97','MixedFourier.Checked97')
    text = replace_once(text, '/-- The physically verified original SC175 certificate supplies this row\'s\n'
                             'local exclusion, with its original phase center, frame and radius. -/',
                        '/-- The published SC175 root checks give local exclusion with this\n'
                        'row\'s original phase center, frame and radius. -/')
    text = replace_once(text, 'theorem excludes_affine (i :', 
                        'theorem excludes_affine (roots : SourceTube.RootChecks) (i :')
    text = replace_once(text, 'SourceTube.Complete.all_exclude (originalIndex i)',
                        'SourceTube.Published.all_exclude roots (originalIndex i)')
    for name in ['installed', 'nonnegative', 'rows', 'rows_at_fourier', 'greatest']:
        text = replace_once(text,f'{name} (i :' if name in {'installed','nonnegative'} else f'{name} (c1 :',
                            f'{name} (roots : SourceTube.RootChecks) '+('(i :' if name in {'installed','nonnegative'} else '(c1 :'))
    for old, new in [('excludes_affine i', 'excludes_affine roots i'), ('installed i c1','installed roots i c1'),
                     ('installed i (c1 i)', 'installed roots i (c1 i)'), ('rows c1 other','rows roots c1 other'),
                     ('nonnegative i (c1 i)', 'nonnegative roots i (c1 i)')]:
        assert old in text, old
        text = text.replace(old,new)
    text = replace_once(text, '    rw [rows_at_fourier]', '    rw [rows_at_fourier roots c1 other i]')
    text = replace_once(text, '#print axioms greatest', 
                        '#print axioms excludes_affine\n#print axioms rows_at_fourier\n#print axioms greatest')
    text = replace_once(text, '``count, ``rows_at_fourier', '``count, ``excludes_affine, ``rows_at_fourier')
    put(JOINT/mixed/'Coverage97FromRootChecks.lean',text.encode())
    return record


def check():
    record = stage()
    for a in range(1,25,4):
        b = min(a+4,25)
        build(f'published-fourier-fit-originals-{a:02d}-{b-1:02d}',NEW,
              [f'{package}.FourierTube.Group{j:02d}' for j in range(a,b)],8)
    build('published-fourier-all-97-local-exclusions-from-root-checks',JOINT,[placement],8)
    local_result = read_audit(JOINT,placement,'MUB6Joint.MixedFourier.SourceTube.Published.all_exclude')
    expected = read_audit(JOINT,group00,'MUB6Joint.MixedFourier.SourceTube.greatest_from_roots')
    local_result['actual_imports'] = checked_inputs(JOINT,placement,[(group00,JOINT)])
    assert local_result['actual_imports'][group00] == expected['olean_sha256']
    build('published-fourier-97-global-atlas-from-root-checks',JOINT,[coverage],8)
    global_result = read_audit(JOINT,coverage,'MUB6Joint.MixedFourier.Checked97.greatest')
    global_result['actual_imports'] = checked_inputs(JOINT,coverage,[(placement,JOINT)])
    assert global_result['actual_imports'][placement] == local_result['olean_sha256']
    report = {'indices':record['original_indices'], 'local':local_result, 'coverage':global_result}
    dst = pending.parent/'fourier-97-local-and-global-conditional-on-original-roots.json'
    put(dst,(json.dumps(report,indent=2)+'\n').encode())
    print(f'Checked local exclusions and atlas lookup for {len(report["indices"])} entries: {dst}',flush=True)


if __name__ == '__main__':
    check()
