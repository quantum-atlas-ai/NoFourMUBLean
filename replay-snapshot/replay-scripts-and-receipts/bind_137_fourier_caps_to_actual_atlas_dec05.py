"""Use the 137 further exact transfer checks at their original mixed atlas indices."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import finished
from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import checked_inputs, read_audit
from stage_137_original_fourier_internal_caps_dec05 import atlas, read_atlas, scratch, experiments
from assemble_phase_atlas_polar import inspect
from export_seed_atlas_polar_shards import emit

folder = Path('MUB6Joint/Mixed')
oq = Path('QatlibOpenQuestions/OpenQuestions/MUB6')
namespace = 'MUB6Joint.MixedFourier.Checked97'


def preserved_tables(seeds, file_index):
    parent = scratch/oq/'PolarAtlasBatch'
    for key, entries in file_index['remaining'].items():
        i = int(key)
        dest = parent/f'Seed{i:04}'
        if not dest.exists():
            emit(parent,'seed',i,seeds[i],128,8,16)
        yield dest


def prepare():
    raw = read_atlas(atlas)
    data = json.loads((scratch/'fourier-internal-cap-index.json').read_bytes())
    exemplar = JOINT/folder/'Transfers2346.lean'
    text = exemplar.read_text()
    comment = '/-- The published cap'
    prefix, main = text.split(comment,1)
    step, _ = main.split('#print axioms cap11',1)
    step = comment+step
    with gzip.open(NEW/'pursuits/mub6/notes/phase-atlas-polar-lean-inputs.json.gz','rt') as f:
        manifest = json.load(f)['records']
    files = {}
    for dest in preserved_tables(raw['seeds'],data):
        label = dest.name
        i = int(label.removeprefix('Seed'))
        row = data['remaining'][str(i)]
        assert inspect(dest)==manifest[label]
        for source in sorted(dest.glob('*.lean')):
            if source.name=='Tables.lean' or 'Chunk' in source.name:
                files[str(source.relative_to(scratch))]=sha256(source.read_bytes()).hexdigest()
        actual = (prefix.replace('PilotT0Seed2346',f'FourierT0.Seed{i}')
                  .replace('PolarAtlasBatch.Seed2346.',f'PolarAtlasBatch.{label}.')
                  .replace('Transfers2346',f'Transfers{i}'))
        names = []
        for record in row['entries']:
            cap, target = record['cap'], record['target_seed']
            s_pos = row['source_index_in_fourier_rows']
            d_pos = record['target_index_in_fourier_rows']
            ids = {'2346':str(i),'2598':str(target),'11':str(cap),'2347':str(i+1)}
            renamed = re.sub(r'(?<!\d)(2346|2598|2347|11)(?!\d)', lambda m:ids[m[0]], step)
            renamed = renamed.replace('let src : Fin charts.length := ⟨0,',
                                      f'let src : Fin charts.length := ⟨{s_pos},')
            renamed = renamed.replace('let dst : Fin charts.length := ⟨2,',
                                      f'let dst : Fin charts.length := ⟨{d_pos},')
            assert f'let src : Fin charts.length := ⟨{s_pos},' in renamed
            assert f'let dst : Fin charts.length := ⟨{d_pos},' in renamed
            assert f'Shard{i}to{i+1}.row{i}cap{cap}_valid' in renamed
            names.append(f'cap{cap}')
            actual += renamed
        actual += '\n'.join(f'#print axioms {name}' for name in names)
        actual += '\nrun_cmd do\n  for decl in [' + ', '.join(chr(96)*2+name for name in names) + '''] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
'''
        actual += f'\nend {namespace}.Transfers{i}\n'
        target = folder/f'Transfers{i}.lean'
        put(scratch/target,actual.encode())
        files[str(target)] = sha256((scratch/target).read_bytes()).hexdigest()
        witness = oq/'FourierT0'/f'Seed{i}.lean'
        files[str(witness)] = sha256((scratch/witness).read_bytes()).hexdigest()
        assert files[str(witness)] == row['lean_source_sha256']
    put(scratch/'actual-137-caps-inputs.json',(json.dumps(files,indent=2)+'\n').encode())
    print('Matched the original cap tables and both published endpoints for 137 further transfers.',flush=True)
    return data,files


def check():
    data,files = prepare()
    while not (finished('published-fourier-97-global-atlas-from-root-checks')
               and all(finished(f'published-fourier-indexed-t0-caps-{i}') for i in (2346,2569,2598,2634))):
        time.sleep(35)
    audited = {}
    for i,row in data['remaining'].items():
        label = f'Seed{int(i):04}'
        owned = {p:d for p,d in files.items()
                 if f'/PolarAtlasBatch/{label}/' in p or p.endswith(f'FourierT0/Seed{i}.lean')
                 or p.endswith(f'Mixed/Transfers{i}.lean')}
        for path,h in owned.items():
            payload = (scratch/path).read_bytes()
            assert sha256(payload).hexdigest()==h
            put((JOINT if path.startswith('MUB6Joint/') else NEW)/path,payload)
        module = f'MUB6Joint.Mixed.Transfers{i}'
        build(f'published-fourier-indexed-t0-caps-{i}',JOINT,[module],8)
        inputs = checked_inputs(JOINT,module,[
            ('MUB6Joint.Mixed.ChartT0AtAtlas',JOINT),
            (f'QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed{i}',None),
            (f'QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.{label}.Tables',None),
        ])
        proofs = {case['cap']:read_audit(JOINT,module,f'{namespace}.Transfers{i}.cap{case["cap"]}')
                  for case in row['entries']}
        audited[i]={'original_inputs':row,'proofs':proofs,'actual_imports':inputs}
        (scratch/'actual-137-caps-verified.json').write_text(json.dumps(audited,indent=2)+'\n')


if __name__ == '__main__':
    check()
