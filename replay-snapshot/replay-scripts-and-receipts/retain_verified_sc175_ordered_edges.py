"""Bind the completed SC175 ordered-edge theorem to the checked sources and blocks."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile

from continue_proofs_dec03 import t
from package_sc175_ordered_edges import package_sources

repo = Path(sys.argv[1])
cwd = t/'sc175-pure-edge-arithmetic'
target = 'KernelAtlas.X.SC175.UpperPairs.Rows.All'
theorem = 'NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.edges_checked'
rel = lambda name: Path(*name.split('.'))
h = lambda path: sha256(path.read_bytes()).hexdigest()
read = lambda path: json.loads(path.read_bytes())
root = rel(target)
objdir = cwd/'.lake/build/lib/lean'
ir = cwd/'.lake/build/ir'
source = cwd/root.with_suffix('.lean')
obj = objdir/root.with_suffix('.olean')
status = t/'sc175-original-upper-all.exit'
assert status.read_text().strip() == '0'
tr = read(obj.with_suffix('.trace'))
assert not tr['synthetic'] and any(path == str(source) for path,_ in tr['inputs'])
logs = ' '.join(entry['message'] for entry in tr['log'])
matched = re.search(re.escape(f"'{theorem}' depends on axioms:")+r'\s*\[([^\]]+)\]',logs)
assert matched and set(axioms:=re.findall(r'[\w.]+',matched[1])) == {'propext','Classical.choice','Quot.sound'}
artefacts=read(ir/root.with_suffix('.setup.json'))['importArts']
blocks={}
for low in range(0,408,24):
    tag=f'Block{low:03}'
    module=f'KernelAtlas.X.SC175.UpperPairs.Rows.{tag}'
    bpath=rel(module)
    assert (t/f'sc175-original-upper-{tag}.exit').read_text().strip()=='0'
    checked=objdir/bpath.with_suffix('.olean')
    selected,=[cwd/p for group in artefacts[module] for p in group if p.endswith('.olean')]
    assert h(selected)==h(checked)
    blocks[module]={'first_labels':[low,low+24],'source_sha256':h(cwd/bpath.with_suffix('.lean')),
                    'olean_sha256':h(selected)}
assert sum(408-i for i in range(408))==83436 and len(blocks)==17
scope=source.read_text()
assert f'theorem edges_checked (b d : Fin labs2.length) (order : b ≤ d)' in scope
assert all(scope.count(m.rsplit('.',1)[1]+'.checked')==1 for m in blocks)
bundle=t/'sc175-ordered-edges-source.tar.gz'
payload=package_sources()
with tarfile.open(bundle) as tar:
    assert tar.getnames()==sorted(payload)
    for member in tar:
        assert member.isfile() and tar.extractfile(member).read()==payload[member.name]

out=repo/'pursuits/mub6/formalization/sc175-ordered-edges-source.tar.gz'
receipt=repo/'pursuits/mub6/notes/sc175-ordered-edges-complete.json'
assert not out.exists() and not receipt.exists()
contents=json.loads(payload['MANIFEST.json'])
result={'theorem':theorem,'module':target,'ascending_pairs':83436,'label_count':408,'axioms':axioms,
        'source_sha256':h(source),'olean_sha256':h(obj),'actual_block_imports':blocks,
        'toolchain':contents['lean_toolchain'],'mathlib':contents['mathlib'],
        'archive':str(out.relative_to(repo)),'archive_sha256':h(bundle),
        'archive_source_manifest_sha256':sha256(payload['MANIFEST.json']).hexdigest(),
        'source_entries':len(contents['source_sha256']),
        'source_manifest_checked_against_build_tree':True}
shutil.copyfile(bundle,out)
receipt.write_text(json.dumps(result,indent=2)+'\n')
print(theorem,h(obj),'438+ source entries:', len(contents['source_sha256']),flush=True)
