"""Regenerate exact T0 checks for all other Fourier-to-Fourier atlas transfers."""
from hashlib import sha256
import json
from pathlib import Path
import sys

from assemble_actual_sc175_upper_join import NEW, put
from continue_97_after_exact_roots_dec05 import pending
from continue_proofs_dec03 import t


experiments = NEW/'pursuits/mub6/experiments'
sys.path.insert(0,str(experiments))
from atlas_affine_transfers import ARCHIVE_SHA, read_atlas
from export_atlas_transfer_shard import geometry_digest, keys

scratch = t/'137-original-fourier-internal-transfers'
atlas = NEW/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz'
exporter = experiments/'export_atlas_transfer_shard.py'


def selective_export():
    """Use the original per-cap exporter with an explicit list of selected rows."""
    original = exporter.read_text()
    before = 'def make_shard(raw, start, stop, output, manifest, *, linear_t1=False):'
    after = 'def make_shard(raw, start, stop, output, manifest, *, linear_t1=False, selected=None):'
    point = '    items = keys(raw, start, stop, linear_t1=linear_t1)'
    assert original.count(before)==1 and original.count(point)==1
    source = original.replace(before,after,1).replace(
        point, point+' if selected is None else selected',1
    )
    scope = {'__name__':'source_transfer_selected_rows','__file__':str(exporter)}
    exec(compile(source,str(exporter),'exec'),scope)
    return scope['make_shard']


def main():
    raw = read_atlas(atlas)
    ids = json.loads((pending/'source-bindings.json').read_bytes())['original_indices']
    assert len(set(ids))==97 and ids[:4]==[2346,2569,2598,2634]
    matched = set(ids)
    scratch.mkdir(exist_ok=True)
    proof_dir = scratch/'QatlibOpenQuestions/OpenQuestions/MUB6/FourierT0'
    proof_dir.mkdir(exist_ok=True,parents=True)
    manifests = scratch/'source'
    manifests.mkdir(exist_ok=True)
    emit = selective_export()
    rows = {}
    for i in ids:
        available = keys(raw,i,i+1)
        selected = [entry for entry in available if entry[3] in matched]
        if not selected or i in ids[:4]:
            continue
        module, meta = proof_dir/f'Seed{i}.lean', manifests/f'Seed{i}.json'
        if module.is_file() or meta.is_file():
            assert module.is_file() and meta.is_file()
        else:
            emit(raw,i,i+1,module,meta,selected=selected)
        receipt = json.loads(meta.read_bytes())
        assert receipt['source_sha256']==ARCHIVE_SHA
        assert receipt['source_seeds']==[i,i+1]
        assert receipt['entries']==selected
        assert receipt['input_geometry_sha256']==[geometry_digest(raw,entry) for entry in selected]
        assert sha256(module.read_bytes()).hexdigest()==receipt['module_sha256']
        rows[i] = {
            'source_index_in_fourier_rows':ids.index(i),
            'entries':[{'cap':cap, 'target_seed':dst,'target_index_in_fourier_rows':ids.index(dst),
                        'winding':wind,'original_transfer_group':group,
                        'geometry_sha256':sha}
                       for (_,cap,group,dst,wind),sha in zip(selected,receipt['input_geometry_sha256'],strict=True)],
            'lean_source_sha256':receipt['module_sha256'],
        }
    assert len(rows)==44 and sum(len(x['entries']) for x in rows.values())==137
    payload = {'source_sha256':ARCHIVE_SHA,'original_exporter_sha256':sha256(exporter.read_bytes()).hexdigest(),
               'complete_internal_T0_count':148,'previous_pilot_caps':11,'remaining':rows}
    put(scratch/'fourier-internal-cap-index.json',(json.dumps(payload,indent=2)+'\n').encode())
    print(f'Bound 137 additional source checks in {len(rows)} exact published rows.',flush=True)


if __name__ == '__main__':
    main()
