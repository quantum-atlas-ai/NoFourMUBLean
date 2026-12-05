"""Retain December 5 checked Group00 sources, imports and kernel output."""
from hashlib import sha256
import json
from pathlib import Path
import re

run = Path(__file__).resolve().parent
work = run/'group00-geometry-qa'
repo = run.parent/'mub6-fourier-sc175-20261204'
archive = repo/'pursuits/mub6/formalization/joint'
notes = repo/'pursuits/mub6/notes'
white = set(('Classical.choice','Quot.sound','propext'))

def hash_file(p):
    return sha256(p.read_bytes()).hexdigest()

def source(module):
    return Path(*module.split('.')).with_suffix('.lean')

def artifact(path, ext):
    return work/'.lake/build/lib/lean'/path.with_suffix(ext)

def successful(key):
    mark, log = (run/(key+suffix) for suffix in ('.exit','.log'))
    return mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns and mark.read_text().strip()=='0'

def actual(module, copied):
    rel = source(module)
    path = work/rel
    trace = artifact(rel,'.trace')
    obj = artifact(rel,'.olean')
    event = json.loads(trace.read_bytes())
    assert not event['synthetic'], module
    assert any(item==str(path) for item,_ in event['inputs']), module
    setup = json.loads((work/'.lake/build/ir'/rel.with_suffix('.setup.json')).read_bytes())
    assert setup['name']==module
    payload = path.read_bytes()
    target = (archive if module.startswith('MUB6Joint') else repo)/rel
    out_cache = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'/event['outputs']['o'][0]
    assert hash_file(out_cache)==hash_file(obj), module
    if target.exists():
        assert target.read_bytes()==payload, module
    else:
        copied[target]=payload
    return event, setup, {
        'source_sha256':hash_file(path),'olean_sha256':hash_file(obj),'trace_sha256':hash_file(trace),
    }

def axe(event):
    pattern = re.compile(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]")
    result = {name : sorted(re.findall(r'[\w.]+',text))
              for msg in event['log'] for name,text in pattern.findall(msg['message'])}
    assert all(set(v) <= white for v in result.values()), result
    return result

def dump(path, value):
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')

def local_imports(module, setup, copied):
    rel = source(module)
    imports = {}
    for dependency in re.findall(r'^import (QatlibOpenQuestions\.[\w.]+|MUB6Joint\.[\w.]+)$',
                                 (work/rel).read_text(),re.M):
        path=source(dependency)
        witness = setup['importArts'][dependency][0][0]
        target = (archive if dependency.startswith('MUB6Joint.') else repo)/path
        assert (target.read_bytes() if target.exists() else copied[target])==(work/path).read_bytes(), dependency
        imports[dependency] = {'source_sha256':hash_file(work/path),
                               'imported_olean_sha256':hash_file(Path(witness))}
    return imports

def main():
    copied = {}
    all_physical = ['ProjectedFirst']
    for seed in (2569,2598,2634):
        if successful(f'group00-quadratic-grid-and-second-box-{seed}'):
            all_physical.extend((f'QuadraticPhysical{seed}',f'CenteredSecond{seed}'))
    assert successful('group00-first-projected-phase-product-kernel')
    physical_file=notes/'fourier-physical-residual-graph.json'
    physical=json.loads(physical_file.read_bytes())
    for short in all_physical:
        mod='MUB6Joint.PilotBox.'+short
        event,setup,summary=actual(mod,copied)
        names=axe(event)
        wanted = 'action' if short=='ProjectedFirst' else 'along' if short.startswith('QuadraticPhysical') else 'norm_le'
        target=mod+'.'+wanted
        assert set(names[target])==white, (target,names)
        summary.update({'theorem':target, 'axioms':names[target], 'actual_imports':local_imports(mod,setup,copied)})
        physical['proofs'][mod]=summary
    corner_file=notes/'fourier-group00-corner-gram-kernel.json'
    corner=json.loads(corner_file.read_bytes())
    for seed in (2598,2634):
        if not successful(f'original-group00-{seed}-corner-grams-in-lean'):
            continue
        rootmod=f'QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed{seed}'
        _, root, base=actual(rootmod+'.All',copied)
        replay=run/'group00-original-corner-bounds'/f'Seed{seed}.json'
        records=json.loads(replay.read_bytes())['records']
        chosen=[r for r in records if r['kind']!='T0']
        expect={f"{rootmod}.Cap{r['cap']:03}.{name.capitalize()}.perturbed_inside"
                for r in chosen for name in r['rational_grams']}
        actual_names=set()
        imports={}
        for k in range(0,len(chosen),4):
            chunk=f'Part{k//4:02}'
            module=rootmod+'.'+chunk
            evt,_,entry=actual(module,copied)
            asset=Path(root['importArts'][module][0][0])
            assert hash_file(asset)==entry['olean_sha256'], module
            a=axe(evt)
            assert all(set(v)==white for v in a.values()) and not (actual_names & a.keys()),module
            actual_names.update(a)
            imports[chunk]={'source_sha256':entry['source_sha256'],'imported_olean_sha256':hash_file(asset),
                            'lemmas':sorted(a)}
        assert expect==actual_names, (seed,expect^actual_names)
        corner['verified_seeds'][str(seed)]={'replay_input_sha256':hash_file(replay),
            'root_source_sha256':base['source_sha256'],'root_olean_sha256':base['olean_sha256'],
            'checked_caps':len(chosen),'checked_bounds':len(expect),'axioms':sorted(white),'actual_imports':imports}
    for path, body in copied.items():
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(body)
    dump(physical_file,physical)
    dump(corner_file,corner)
    print(all_physical)
    print([(k,v['checked_caps'],v['checked_bounds']) for k,v in corner['verified_seeds'].items()])

if __name__=='__main__':
    main()
