"""Bind the completed original corner-gram checks to their generated sources and proof objects."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import t
from stage_group00_corner_gram_checks import basis, data, group, prefix, project, seeds


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ready(seed):
    p=t/f'original-group00-{seed}-corner-grams-in-lean'
    log,status=p.with_suffix('.log'),p.with_suffix('.exit')
    return (log.is_file() and status.is_file() and status.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and status.read_text().strip()=='0')


def check(seed, manifest, report):
    branch=basis/group/f'Seed{seed}'
    proof_data=data/f'Seed{seed}.json'
    assert digest(proof_data)==report['inputs'][str(seed)]['source_data_sha256']
    raw=json.loads(proof_data.read_bytes())
    exported=[f'{prefix}.Seed{seed}.Cap{row["cap"]:03}.{kind.capitalize()}.perturbed_inside'
              for row in raw['records'] for kind in row.get('rational_grams',{})]
    expect={'propext','Classical.choice','Quot.sound'}
    assert len(exported)==manifest['gram_count']
    obj_root=project/'.lake/build/lib/lean'/branch
    assembled=obj_root/'All.olean'
    tr=json.loads(assembled.with_suffix('.trace').read_bytes())
    assert not tr['synthetic'] and any(Path(p)==project/branch/'All.lean' for p,_ in tr['inputs'])
    tree=json.loads((project/'.lake/build/ir'/branch/'All.setup.json').read_bytes())['importArts']
    found=set()
    shards={}
    for name,expected_src_hash in manifest['source_sha256'].items():
        src=project/branch/(name+'.lean')
        assert digest(src)==expected_src_hash,src
        obj=obj_root/(name+'.olean')
        traced=json.loads(obj.with_suffix('.trace').read_bytes())
        assert not traced['synthetic'] and any(Path(p)==src for p,_ in traced['inputs'])
        real_name=f'{prefix}.Seed{seed}.{name}'
        actual, = [project/path for row in tree[real_name] for path in row if path.endswith('.olean')]
        assert digest(obj)==digest(actual),name
        msgs='\n'.join(x['message'] for x in traced['log'])
        verify_names=[]
        for claim in exported:
            m=re.search(re.escape(f"'{claim}' depends on axioms:")+r'\s*\[([^\]]+)\]',msgs)
            if not m:
                continue
            ax=set(re.findall(r'[\w.]+',m[1]))
            assert ax==expect and claim not in found,(name,claim,ax)
            verify_names.append(claim)
            found.add(claim)
        assert verify_names,(seed,name)
        shards[name]={'source_sha256':expected_src_hash,'imported_olean_sha256':digest(actual),
                     'audited_declarations':verify_names}
    assert set(exported)==found,seed
    return {'replay_input_sha256':digest(proof_data),'root_source_sha256':digest(project/branch/'All.lean'),
            'root_olean_sha256':digest(assembled),'checked_caps':manifest['caps'],
            'checked_bounds':len(found),'axioms':sorted(expect),'actual_imports':shards}


def main():
    worktree=Path(sys.argv[1])
    notes=worktree/'pursuits/mub6/notes'
    source=json.loads((notes/'fourier-group00-corner-arithmetic.json').read_bytes())
    manifest=json.loads((data/'prepared-lean-sources.json').read_bytes())
    pkg=json.loads((project/'lake-manifest.json').read_bytes())
    mathlib=next(d['rev'] for d in pkg['packages'] if d['name']=='mathlib')
    records={str(i):check(i,manifest[str(i)],source) for i in seeds if ready(i)}
    assert records
    report={
        'scope':'Lean checks of the original caps and exact rational affine predictors. The named conclusion is valid for any residual meeting its rational budget.',
        'lean_toolchain':(project/'lean-toolchain').read_text().strip(),
        'mathlib_revision':mathlib,
        'arithmetic_replay':'pursuits/mub6/experiments/replay_group00_corner_bounds.py',
        'lean_shard_generator':'pursuits/mub6/experiments/export_group00_corner_bounds_lean.py',
        'verified_seeds':records,
    }
    output=notes/'fourier-group00-corner-gram-kernel.json'
    output.write_text(json.dumps(report,indent=2)+'\n')
    print({seed:(j['checked_caps'],j['checked_bounds']) for seed,j in records.items()},flush=True)


if __name__=='__main__':
    main()
