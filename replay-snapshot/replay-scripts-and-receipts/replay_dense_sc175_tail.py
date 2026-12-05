"""Replay the longest pending SC175 root certificates in an isolated Lake project."""
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import build, t
from retain_sc175_pinned_cell import receipt

primary = t/'sc175-light-qa'
secondary = t/'sc175-light-tail-replay'
tag='KernelAtlas.X.SC175.Subslabs'
prefix = Path('KernelAtlas/X/SC175/Subslabs')
objects = primary/'.lake/build/lib/lean'/prefix
parts=t/'sc175-partitions'


def exact_sources(targets):
    waiting=deque(targets)
    seen=set()
    while waiting:
        module=waiting.popleft()
        if module in seen:
            continue
        seen.add(module)
        path=Path(*module.split('.')).with_suffix('.lean')
        code=(primary/path).read_bytes()
        yield path,code
        matching=re.findall(r'^(?:public )?import (KernelAtlas\.[\w.]+)[ \t]*$',code.decode(),re.M)
        waiting.extend(matching)


def valid_primary(cell):
    obj=objects/(cell+'.olean')
    if not obj.is_file() or not obj.with_suffix('.trace').is_file():
        return False
    tr=json.loads(obj.with_suffix('.trace').read_bytes())
    a,b=map(int,cell[4:].split('_'))
    claim=f"sub2_{a}_{b}' depends on axioms: [propext]"
    return not tr['synthetic'] and any(claim in log['message'] for log in tr['log'])


def setup():
    candidates = sorted(((len(json.loads(p.read_bytes())['words']),p.stem)
                         for p in parts.glob('Cell*.json') if not valid_primary(p.stem)), reverse=True)
    assert len(candidates) > 12
    plan=candidates[:10]
    targets=[tag+'.'+cell for _,cell in plan]
    secondary.mkdir()
    meta={}
    for f,payload in exact_sources(targets):
        out=secondary/f
        out.parent.mkdir(parents=True,exist_ok=True)
        out.write_bytes(payload)
        meta[str(f)]=sha256(payload).hexdigest()
    for name in ['lean-toolchain','lakefile.toml','lake-manifest.json']:
        (secondary/name).write_bytes((primary/name).read_bytes())
    (secondary/'exact-tail-source-plan.json').write_text(json.dumps({'cells':plan,'sources':meta},indent=2)+'\n')
    print('Prepared exact source in an isolated build tree:',plan,flush=True)
    return plan,meta


def run(plan,meta):
    record_file=secondary/'verified-tail-receipts.json'
    done=json.loads(record_file.read_bytes()) if record_file.exists() else {}
    for cell, previous in done.items():
        spec=next((count for count,name in plan if name==cell),None)
        assert spec==previous['words']
        for path,digest in previous['source_files'].items():
            assert sha256((secondary/path).read_bytes()).hexdigest()==meta[path]==digest
    for count,name in plan:
        if name in done or valid_primary(name):
            continue
        module=tag+'.'+name
        key='sc175-isolated-tail-'+name
        for memory in [4,8]:
            run_key=key+f'-{memory}gib'
            marker=t/(run_key+'.exit')
            log=t/(run_key+'.log')
            terminal_failure=(marker.exists() and log.exists()
                and marker.stat().st_mtime>=log.stat().st_mtime
                and marker.read_text().strip()!='0')
            if memory<8 and terminal_failure and 'excessive memory consumption' in log.read_text():
                continue
            try:
                build(run_key,secondary,[module],memory)
                break
            except RuntimeError:
                if memory==8 or 'excessive memory consumption' not in log.read_text():
                    raise
        i,j=map(int,name[4:].split('_'))
        proof=receipt(secondary,secondary,i,j)
        assert proof['words']==count
        assert all(meta[p]==h and sha256((primary/p).read_bytes()).hexdigest()==h for p,h in proof['source_files'].items())
        done[name]=proof
        data=secondary/'verified-tail-receipts.json'
        tmp=data.with_suffix('.next')
        tmp.write_text(json.dumps(done,indent=2)+'\n')
        tmp.replace(data)
        print(name,proof['olean_sha256'],flush=True)


if __name__=='__main__':
    source_plan=secondary/'exact-tail-source-plan.json'
    if source_plan.is_file():
        frozen=json.loads(source_plan.read_bytes())
        run(frozen['cells'],frozen['sources'])
    else:
        run(*setup())
