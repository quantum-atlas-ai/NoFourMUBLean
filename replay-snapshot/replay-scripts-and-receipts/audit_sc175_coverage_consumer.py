from hashlib import sha256
import json
from pathlib import Path
import re
import sys

canonical = Path(sys.argv[1])
project = Path.cwd() / 'sc175-native-shared-geometry'
stem = 'SC175Consumer/CoverFromAuditedParams'
source = project / (stem + '.lean')
build = project / '.lake/build'
out = build / 'lib/lean' / (stem + '.olean')
trace = json.loads(out.with_suffix('.trace').read_bytes())
setup = json.loads((build / 'ir' / (stem + '.setup.json')).read_bytes())
digest = lambda path: sha256(path.read_bytes()).hexdigest()
assert Path('sc175-cover-from-audited-five-window-parameters.exit').read_text().strip() == '0'
assert not trace['synthetic'] and any(k == str(source) for k, _ in trace['inputs'])
namespace = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover'
axioms = ['Classical.choice', 'Quot.sound', 'propext']
logs = '\n'.join(record['message'] for record in trace['log'])
declarations = {}
for theorem in ['parameter_check', 'covered_at_bars']:
    name = namespace + '.' + theorem
    matched = re.search(re.escape(f"'{name}' depends on axioms:") + r'\s*\[([^\]]+)\]', logs)
    assert matched is not None
    assert sorted(re.findall(r'[\w.]+', matched[1])) == axioms
    declarations[name] = axioms

modules = ['KernelAtlas.SC175Replay.LabelChecks', 'KernelAtlas.X.SC175.L2Data',
           'KernelAtlas.Tangent2L', 'SC175Consumer.NextFive', 'SC175Consumer.PublishedOperator']
imports = {}
for name in modules:
    imported, = [project / f for row in setup['importArts'][name] for f in row if f.endswith('.olean')]
    imports[name] = {'imported_olean_sha256': digest(imported)}
    file = Path(name.replace('.', '/') + '.lean')
    packaged = canonical / 'pursuits/mub6/formalization/sc175-next-five/geometry' / file
    if name.startswith('SC175Consumer.'):
        assert digest(packaged) == digest(project / file)
        imports[name]['canonical_source'] = str(packaged.relative_to(canonical))
        imports[name]['source_sha256'] = digest(packaged)

source_name = Path('pursuits/mub6/formalization/sc175-next-five/geometry') / (stem + '.lean')
(canonical / source_name).write_bytes(source.read_bytes())
manifest = json.loads((project / 'lake-manifest.json').read_bytes())
receipt = {
    'scope': 'The original tangent parameter certificate and continuous SC175 coverage at the published radii and operator. Coverage requires the ordered family of original root checks.',
    'module': stem.replace('/', '.'),
    'source': str(source_name),
    'source_sha256': digest(source),
    'olean_sha256': digest(out),
    'lake_dependency_hash': trace['depHash'],
    'lean_toolchain': (project / 'lean-toolchain').read_text().strip(),
    'revisions': {p['name']: p['rev'] for p in manifest['packages'] if p['name'] in {'hadamard6_formal','mathlib'}},
    'declarations': declarations,
    'actual_imports': imports,
}
target = canonical / 'pursuits/mub6/notes/sc175-coverage-consumer-kernel.json'
target.write_text(json.dumps(receipt, indent=2) + '\n')
print(target)

