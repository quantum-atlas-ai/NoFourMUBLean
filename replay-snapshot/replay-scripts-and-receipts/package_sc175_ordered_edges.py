"""Prepare replayable sources for the released SC175 ordered-edge certificate."""
import gzip
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import tarfile
import tomllib

from continue_proofs_dec03 import t

edge_root = t / 'sc175-pure-edge-arithmetic'
common_root = t / 'sc175-light-qa'
generated = t / 'sc175-upper-arithmetic-replay'
target = 'KernelAtlas.X.SC175.UpperPairs.Rows.All'
import_re = re.compile(r'^(?:public )?import (KernelAtlas\.[\w.]+)[ \t]*$', re.M)
roots = (edge_root, common_root)


def module_path(module):
    return Path(*module.split('.')).with_suffix('.lean')


def project_sources():
    projects = {root: {} for root in roots}
    queue = [target]
    seen = set()
    while queue:
        module = queue.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = module_path(module)
        root, = [r for r in roots if (r / relative).is_file()]
        source = (root / relative).read_text()
        projects[root][module] = source.encode()
        if module.startswith('KernelAtlas.X.SC175.UpperPairs.'):
            assert (generated / relative).read_text() == source
        queue.extend(import_re.findall(source))
    return projects


def matched_config(config, modules):
    raw = config.read_text()
    record = tomllib.loads(raw)
    library, = record['lean_lib']
    for field in ('roots', 'globs'):
        assert field in library
        raw, n = re.subn(rf'^{field} = \[[^\n]*\]$', f'{field} = {json.dumps(sorted(modules))}',
                         raw, flags=re.M)
        assert n == 1
    return raw.encode()


def package_sources():
    projects = project_sources()
    retained = {}
    for project, files in projects.items():
        for module, payload in files.items():
            retained[f'{project.name}/{module_path(module)}'] = payload
        for name in ['lean-toolchain', 'lake-manifest.json']:
            retained[f'{project.name}/{name}'] = (project / name).read_bytes()
    retained[f'{edge_root.name}/lakefile.toml'] = matched_config(edge_root/'lakefile.toml', projects[edge_root])
    retained[f'{common_root.name}/sc175-shared-core.toml'] = matched_config(
        common_root/'sc175-shared-core.toml', projects[common_root])
    retained[f'{common_root.name}/lakefile.toml'] = retained[f'{common_root.name}/sc175-shared-core.toml']
    expected = {f'KernelAtlas.X.SC175.UpperPairs.Rows.Row{i:03}' for i in range(408)}
    assert expected <= projects[edge_root].keys()
    metadata = {
        'target': target,
        'mathlib': '56a005855ea17e0b0958f73ec801ae140b0a1679',
        'lean_toolchain': (edge_root/'lean-toolchain').read_text().strip(),
        'original_inputs': json.loads((t/'sc175-pair-hints/source.json').read_bytes()),
        'source_sha256': {path: sha256(data).hexdigest() for path,data in sorted(retained.items())},
    }
    retained['MANIFEST.json'] = (json.dumps(metadata, indent=2) + '\n').encode()
    return retained


def archive(retained):
    out = t / 'sc175-ordered-edges-source.tar.gz'
    with out.open('xb') as stream, gzip.GzipFile(fileobj=stream, filename='', mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode='w', format=tarfile.USTAR_FORMAT) as tar:
            for path, data in sorted(retained.items()):
                member = tarfile.TarInfo(name=path)
                member.mode = 0o644
                member.size = len(data)
                tar.addfile(member, BytesIO(data))
    with tarfile.open(out) as tar:
        assert [member.name for member in tar] == sorted(retained)
        for member in tar:
            assert member.isfile() and tar.extractfile(member).read() == retained[member.name]
    print(len(retained), 'files', out.stat().st_size, 'bytes', sha256(out.read_bytes()).hexdigest())


if __name__ == '__main__':
    archive(package_sources())
