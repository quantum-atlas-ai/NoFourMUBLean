"""Repair imports before the already queued first-ball build enters the pool."""
from collections import deque
from functools import cache
import hashlib
import json
import re
import os
from pathlib import Path
import signal
import subprocess
import sys

from continue_proofs_dec03 import e, env, t

base = t / 'first-physical-using-shared-arithmetic'
oq = base / 'oq'
joint = oq / '.lake/mub6-joint/work/package'
geometry = oq / '.lake/mub6-upstream'
numeric = t / 'seed0-light-qa'
roots = (oq, joint, geometry / 'kernel_atlas/lean', geometry / 'lean',
         geometry / 'lean/Step1Gen/lean', numeric)
module_path = Path('MUB6Joint/Seed0TerminalCatalog.lean')
catalog = joint / module_path
generated = t / 'first-terminal-catalog-fixed-source.lean'
catalog_sha = 'c533e066505e7d311b99c532568a6d86a38ba3160565918b2b70371ca49a7ef1'
import_re = re.compile(r'^(?:(?:public|private|meta|all) )*import ([\w.]+)[ \t]*$', re.M)
prefixes = ('MUB6Joint.', 'QatlibOpenQuestions.', 'NoFourMUBs.', 'KernelAtlas.')


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def legacy(text):
    assert text.startswith('module\n')
    result = text.removeprefix('module\n\n')
    result = re.sub(r'^public (import )', r'\1', result, flags=re.M)
    result = result.replace('@[expose] public section\n', '')
    assert not re.search(r'^(?:module$|public |private import |@\[expose\])', result, re.M)
    assert import_re.findall(text) == import_re.findall(result)
    return result


@cache
def locate(module):
    path = Path(*module.split('.')).with_suffix('.lean')
    files = [root / path for root in roots if (root / path).is_file() or root / path == catalog]
    if len(files) != 1:
        raise ValueError((module, files))
    return files[0]


def close_imports(catalog_text):
    sources = {catalog: catalog_text}
    pending = deque(['MUB6Joint.CertifiedFirstSeed'])
    graph = {}
    while pending:
        module = pending.popleft()
        if module in graph:
            continue
        path = locate(module)
        if path not in sources:
            sources[path] = path.read_text()
        imports = tuple(x for x in import_re.findall(sources[path]) if x.startswith(prefixes))
        graph[module] = (path, imports)
        pending.extend(imports)

    mode = {name: sources[path].startswith('module\n') for name, (path, _) in graph.items()}
    while True:
        changes = [name for name, (_, imports) in graph.items() if mode[name]
                   and any(not mode[dep] for dep in imports)]
        if not changes:
            break
        for name in changes:
            mode[name] = False
    converted = {}
    for name, (path, _) in graph.items():
        if sources[path].startswith('module\n') and not mode[name]:
            assert path == catalog or path.is_relative_to(oq / 'QatlibOpenQuestions/OpenQuestions/MUB6'), path
            converted[path] = legacy(sources[path])
    return sources, converted, len(graph)


def paused_before_admission(pidfd, pid):
    children = Path(f'/proc/{pid}/task/{pid}/children')
    leases = json.loads(subprocess.check_output([e, '--project', joint, 'pool', 'status'], env=env, text=True))
    assert not children.read_text().strip() and all(x['pid'] != pid for x in leases['leases'])
    state = Path(f'/proc/{pid}/status').read_text()
    assert re.search(r'^State:\s+T', state, re.M), state.splitlines()[:4]


def replace(path, content):
    temp = path.with_suffix('.lean.staged')
    with temp.open('x') as fd:
        fd.write(content)
    temp.replace(path)


def main(pid):
    text = generated.read_text()
    assert sha(text) == catalog_sha
    assert not catalog.exists()
    before, updates, reachable = close_imports(text)
    assert catalog in updates
    required = oq / 'QatlibOpenQuestions/OpenQuestions/MUB6/Seed0EdgeTransport.lean'
    assert required in updates
    log = t / 'first-seed-from-shared-arithmetic-and-complete-physical-graph.log'
    assert Path(f'/proc/{pid}/fd/1').resolve() == log
    assert Path(f'/proc/{pid}/cwd').resolve() == joint
    args = Path(f'/proc/{pid}/cmdline').read_bytes().split(b'\0')
    assert args[-4:-1] == [b'lake', b'build', b'MUB6Joint.CertifiedFirstSeed']
    note = base / 'certified-first-seed-source-preflight.json'
    assert not note.exists()
    with os.fdopen(os.pidfd_open(pid), 'rb') as fd:
        signal.pidfd_send_signal(fd.fileno(), signal.SIGSTOP)
        try:
            paused_before_admission(fd.fileno(), pid)
            for path, new in updates.items():
                if path != catalog:
                    assert path.read_text() == before[path]
                replace(path, new)
            data = {'target': 'MUB6Joint.CertifiedFirstSeed', 'reachable_project_modules': reachable,
                    'generated_catalog_sha256': catalog_sha,
                    'terminal_bins': 21277, 'labels': 741,
                    'source_bindings': {str(path.relative_to(oq)): {'before_sha256': sha(before[path]),
                                         'after_sha256': sha(new)}
                                        for path, new in updates.items()}}
            with note.open('x') as out:
                json.dump(data, out, indent=2)
                out.write('\n')
        finally:
            signal.pidfd_send_signal(fd.fileno(), signal.SIGCONT)
    print(reachable, 'scoped modules; patched', ', '.join(str(path.relative_to(oq)) for path in updates), flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]))
