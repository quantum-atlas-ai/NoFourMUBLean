"""Read the compiled current-lock first-ball physical row prefix and audit the objects."""
from hashlib import sha256
import json
from pathlib import Path
import re

from continue_proofs_dec03 import t

workspace = t/'first-physical-using-shared-arithmetic'
oq = workspace/'oq'
joint = oq/'.lake/mub6-joint/work/package'
source_family = Path('QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PairRows')
objects = oq/'.lake/build/lib/lean'/source_family
preflight = workspace/'certified-first-seed-source-preflight.json'
theorem_pattern = re.compile(
    r"'(QatlibOpenQuestions\.MUB6\.Seed0Support\.Row(\d+)\.physical)' depends on axioms:\s*\[([^\]]+)\]")
whitelist = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def rows():
    exact = json.loads(preflight.read_bytes())['source_bindings']
    found = {}
    readback = {}
    for artifact in sorted(objects.glob('Rows*.olean')):
        trace = artifact.with_suffix('.trace')
        if not trace.is_file():
            continue
        old_ino = (artifact.stat().st_ino, trace.stat().st_ino)
        audit = json.loads(trace.read_bytes())
        if audit.get('synthetic'):
            continue
        previous = source_family/artifact.with_suffix('.lean').name
        source = oq/previous
        assert any(Path(path)==source for path,_ in audit['inputs']), source
        assert digest(source)==exact[str(previous)]['after_sha256'], source
        module = '.'.join(previous.with_suffix('').parts)
        snapshot = {'source_sha256':digest(source), 'olean_sha256':digest(artifact),
                    'trace_sha256':digest(trace), 'theorems': []}
        entries = theorem_pattern.findall('\n'.join(item['message'] for item in audit['log']))
        assert entries, module
        for name, i, raw in entries:
            i = int(i)
            axioms = set(re.findall(r'[\w.]+', raw))
            assert axioms <= whitelist and i not in found, (name, axioms)
            found[i] = module
            snapshot['theorems'].append({'name':name,'index':i,'axioms':sorted(axioms)})
        assert old_ino == (artifact.stat().st_ino, trace.stat().st_ino), module
        readback[module] = snapshot
    return found, readback


def main():
    manifest = json.loads((joint/'lake-manifest.json').read_bytes())
    rev = next(pkg['rev'] for pkg in manifest['packages'] if pkg['name']=='Qatlib')
    assert rev == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    found, readback = rows()
    end = next((i for i in range(741) if i not in found), 741)
    assert set(found)==set(range(end))
    receipt = {
        'scope': 'Current-lock first-ball original label physical rows audited from the actual Lean objects.',
        'lean_toolchain':(joint/'lean-toolchain').read_text().strip(),
        'qatlib_revision':rev,
        'source_preflight_sha256':digest(preflight),
        'original_graph_rows':741,
        'checked_row_interval':[0,end],
        'original_unordered_pairs_in_checked_rows':sum(range(end)),
        'object_count':len(readback),
        'objects':readback,
    }
    output = t/f'first-current-lock-physical-prefix-{end}.json'
    data = json.dumps(receipt, indent=2)+'\n'
    if output.exists():
        assert output.read_text()==data
    else:
        pending = output.with_suffix('.pending')
        pending.write_text(data)
        pending.replace(output)
    print(output)
    print(end, len(readback), sum(range(end)))


if __name__=='__main__':
    main()
