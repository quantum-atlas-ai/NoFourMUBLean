"""Audit the first physical seed against the exact numeric and graph imports."""
import json
import re
from hashlib import sha256
from pathlib import Path
import sys
import time

from continue_proofs_dec03 import call, e, t

base = t / 'first-physical-using-shared-arithmetic'
oq = base / 'oq'
joint = oq / '.lake/mub6-joint/work/package'
numeric = t / 'seed0-light-qa'
key = 'first-seed-from-shared-arithmetic-and-complete-physical-graph'
module = 'MUB6Joint.CertifiedFirstSeed'
ball = 'MUB6Joint.FirstBallChecks'
tree = 'MUB6Joint.FirstArithmetic.Whole'
rows = 'QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows'

decls = [module + '.certified', module + '.excludes', 'MUB6Joint.Seed0Native.integer_checks',
         'QatlibOpenQuestions.MUB6.Seed0Support.all_actual_pairs']
whitelist = {'propext', 'Classical.choice', 'Quot.sound'}


def module_path(name):
    return Path(*name.split('.'))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def obj(project, name):
    return project / '.lake/build/lib/lean' / module_path(name).with_suffix('.olean')


def bound_import(setup, name):
    path, = [joint / name for group in setup[name] for name in group if name.endswith('.olean')]
    return path


def ready():
    status = t / (key + '.exit')
    log = t / (key + '.log')
    while not (status.exists() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(20)
    if status.read_text().strip() != '0':
        sys.exit('The first seed compilation ended before its audit. See ' + str(log))


def run_audit():
    ready()
    source = joint / module_path(module).with_suffix('.lean')
    artifact = obj(joint, module)
    trace = read(artifact.with_suffix('.trace'))
    assert not trace['synthetic'] and any(path == str(source) for path, _ in trace['inputs'])
    setup = read(joint / '.lake/build/ir' / module_path(module).with_suffix('.setup.json'))['importArts']
    components = {}
    for name, project in [(ball, joint), (tree, numeric), (rows, oq)]:
        actual = bound_import(setup, name)
        expected = obj(project, name)
        assert digest(actual) == digest(expected)
        components[name] = {'source_sha256': digest(project / module_path(name).with_suffix('.lean')),
                            'olean_sha256': digest(actual)}
    original_tree = '30f27fb5de6b85cee66156522a692a45a8f4afd5dae5ddf95b513ade3773feb9'
    assert components[tree]['olean_sha256'] == original_tree
    preflight = read(base / 'certified-first-seed-source-preflight.json')
    for path, hashes in preflight['source_bindings'].items():
        assert digest(oq / path) == hashes['after_sha256']

    leaf = joint / 'VerifyCertifiedFirstSeed.lean'
    lines = [f'import {module}', 'import Lean.Util.CollectAxioms',
             'set_option autoImplicit false', 'set_option warningAsError true']
    for name in decls:
        lines += [f'#check @{name}', f'#print axioms {name}']
    quoted = ', '.join(''.join((chr(96), chr(96), d)) for d in decls)
    lines.extend(['run_cmd do', f'  for decl in #[{quoted}] do',
                  '    for ax in ← Lean.collectAxioms decl do',
                  '      unless #[' + ', '.join(chr(96)*2 + ax for ax in sorted(whitelist)) + '].contains ax do',
                  '        throwError "{decl} depends on {ax}"'])
    text = '\n'.join(lines) + '\n'
    if leaf.exists():
        assert leaf.read_text() == text
    else:
        leaf.write_text(text)
    audit = 'independent-audit-on-complete-first-seed'
    call(audit, [e, 'run', '--no-prepare', '--allow-local-heavy', '--jobs', '1',
                 '--lean-threads', '1', '--memory-budget', '6GiB', '--local-pool-cpu', '4',
                 '--local-pool-mib', '24576', '--module-timeout', '10800',
                 '--stage-timeout', '604800', '--', 'lake', '--no-build', 'lean', leaf.name], joint)

    log = (t / (audit + '.log')).read_text()
    records = {}
    for name in decls:
        match = re.search(re.escape(f"'{name}' depends on axioms:") + r'\s*\[([^\]]*)\]', log)
        assert match and (axioms := set(re.findall(r'[\w.]+', match[1]))) <= whitelist, name
        records[name] = sorted(axioms)
    lock = read(joint / 'lake-manifest.json')
    qrev, = [dep['rev'] for dep in lock['packages'] if dep['name'] == 'Qatlib']
    assert qrev == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    result = {'qatlib_revision': qrev, 'lean_toolchain': (joint/'lean-toolchain').read_text().strip(),
              'consumer': {'source_sha256': digest(source), 'olean_sha256': digest(artifact)},
              'proof_bindings': components, 'audit_source_sha256':digest(leaf),
              'source_preflight_sha256': digest(base / 'certified-first-seed-source-preflight.json'),
              'axioms': records}
    receipt = t / 'verified-complete-first-seed-closed-consumer.json'
    with receipt.open('x') as fd:
        json.dump(result, fd, indent=2)
        fd.write('\n')


if __name__ == '__main__':
    run_audit()
