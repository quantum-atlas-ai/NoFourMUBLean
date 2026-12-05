"""Connect the two newly audited root pairs to the original SC175 radii."""
from pathlib import Path
import sys

from continue_native_sc175_windows_at_published import body, checked_inputs, digest, read
from continue_proofs_dec03 import build, t

out = t/'sc175-upper-shared-geometry'
picked = ((5,8),(6,3))
operator = 'SC175Consumer.WindowAtPublished'
root = 'KernelAtlas.X.SC175.Subslabs.'
module = 'SC175Consumer.RecoveredBarsExtras'
name = Path(*module.split('.'))
result = t/'sc175-recovered-extra-at-published-bars.json'
group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extra'
key = 'sc175-two-additional-windows-at-published-radii'
if sys.argv[1:] == ['--eleven-eight']:
    picked = ((11,8),)
    module = 'SC175Consumer.RecoveredBarsElevenEight'
    name = Path(*module.split('.'))
    result = t/'sc175-cell11-08-continuous-receipt.json'
    group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.ElevenEight'
    key = 'sc175-window-11-08-at-published-radii'
if sys.argv[1:] == ['--seven-six']:
    picked = ((7,6),)
    module = 'SC175Consumer.RecoveredBarsSevenSix'
    name = Path(*module.split('.'))
    result = t/'sc175-cell07-06-continuous-receipt.json'
    group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.SevenSix'
    key = 'sc175-window-07-06-at-published-radii'
if sys.argv[1:] == ['--two-seven']:
    picked = ((2,7),)
    module = 'SC175Consumer.RecoveredBarsTwoSeven'
    name = Path(*module.split('.'))
    result = t/'sc175-cell02-07-continuous-receipt.json'
    group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.TwoSeven'
    key = 'sc175-window-02-07-at-published-radii'


def select():
    found = checked_inputs()
    return {pair:found[pair] for pair in picked}


def install(results):
    text = body(results)
    text = text.replace('namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover\n',
                        f'namespace {group}\n')
    text = text.replace('end NoFourMUBs.KernelAtlas.X.SC175.AuditCover\n',
                        f'end {group}\n')
    (out/name.with_suffix('.lean')).write_text(text)


def record(results):
    import json
    import re
    source = out/name.with_suffix('.lean')
    obj = out/'.lake/build/lib/lean'/name.with_suffix('.olean')
    trace = obj.with_suffix('.trace')
    doc = read(trace)
    assert not doc['synthetic'] and any(Path(path)==source for path,_ in doc['inputs'])
    theorem = group+'.recovered_at_bars'
    expected = {'Classical.choice','Quot.sound','propext'}
    logs = '\n'.join(msg['message'] for msg in doc['log'])
    audited = re.search(re.escape(f"'{theorem}' depends on axioms:")+r'\s*\[([^\]]+)\]',logs)
    assert audited and set(re.findall(r'[\w.]+',audited[1]))==expected
    imports = read(out/'.lake/build/ir'/name.with_suffix('.setup.json'))['importArts']
    original = {}
    for cell, proof in results.values():
        hit, = [Path(item) for arr in imports[root+cell] for item in arr if item.endswith('.olean')]
        heard = digest(hit)
        assert heard==proof['olean_sha256'], (cell,heard,proof)
        original[cell]={'source_sha256':proof['source_sha256'],'imported_olean_sha256':heard}
    op, = [Path(item) for arr in imports[operator] for item in arr if item.endswith('.olean')]
    report = {'statement':theorem,'source_sha256':digest(source),'trace_sha256':digest(trace),
              'olean_sha256':digest(obj),'axioms':sorted(expected),
              'window_geometry_olean_sha256':digest(op),'original_roots':original}
    result.write_text(json.dumps(report,indent=2)+'\n')
    print(list(original), flush=True)


if __name__=='__main__':
    exact = select()
    install(exact)
    build(key,out,[module],6)
    record(exact)
