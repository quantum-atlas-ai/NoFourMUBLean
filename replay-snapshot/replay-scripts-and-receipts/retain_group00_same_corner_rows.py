"""Keep the four native T0 shards only after checking their nineteen rows against the original atlas."""
import fcntl
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from continue_proofs_dec03 import t, w

sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_atlas_transfer_shard import check_partition, read_atlas

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stage():
    rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
    source=t/'group00-source-t0'
    qa=t/'group00-geometry-qa'
    certificate=w/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz'
    original=read_atlas(certificate)
    receipt={'atlas_sha256':sha(certificate),'toolchain':(qa/'lean-toolchain').read_text().strip(),
             'scope':'All same-corner (T0) caps in the four original Group00 seed records.',
             'reproduce':'pursuits/mub6/experiments/export_atlas_transfer_shard.py','seeds':{}}
    sources={}
    for n,count in ((2346,1),(2569,3),(2598,5),(2634,10)):
        name=f'PilotT0Seed{n}'
        f=source/(name+'.json')
        check_partition(original,[f],n,n+1,source/rel)
        manifest=json.loads(f.read_bytes())
        assert len(manifest['entries'])==count
        rp=rel/(name+'.lean')
        assert (qa/rp).read_bytes()==(source/rp).read_bytes()
        assert manifest['module_sha256']==sha(qa/rp)
        obj=qa/'.lake/build/lib/lean'/rp.with_suffix('.olean')
        tr=json.loads(obj.with_suffix('.trace').read_bytes())
        assert not tr['synthetic'] and obj.stat().st_size
        assert any(k==str((qa/rp).resolve()) for k,_ in tr['inputs'])
        logs='\n'.join(x['message'] for x in tr['log'])
        allowed={'propext','Classical.choice','Quot.sound'}
        audits={}
        for decl in (manifest['theorem'],manifest['charted_theorem']):
            m=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",logs)
            assert m is not None,decl
            al=[s.strip() for s in m[1].split(',')]
            assert set(al)<=allowed
            audits[decl]=al
        public,server,private=tr['outputs']['o']
        for local,art in [(obj,public),(Path(str(obj)+'.server'),server),(Path(str(obj)+'.private'),private)]:
            cache=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'/art
            assert sha(local)==sha(cache),(name,art)
        receipt['seeds'][n]={'entries':manifest['entries'],'input_geometry_sha256':manifest['input_geometry_sha256'],
                             'source':str(rp),'source_sha256':sha(qa/rp),'olean_sha256':sha(obj),
                             'olean_private_sha256':sha(Path(str(obj)+'.private')),'axioms':audits}
        sources[rp]=(qa/rp).read_bytes()
    local=Path('pursuits/mub6/notes/fourier-group00-same-corner.json')
    sources[local]=(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n').encode()
    hand=Path('pursuits/mub6/HANDOVER.md')
    with (t/'local-delivery.lock').open('a') as guard:
        fcntl.flock(guard,fcntl.LOCK_EX)
        for rp,bytes_ in sources.items():
            if (w/rp).exists(): assert (w/rp).read_bytes()==bytes_,rp
            else: (w/rp).write_bytes(bytes_)
        para='四个 Fourier 种子的全部 19 个同角转移（T0）已核验原始参数图。种子 2346、2569、2598、2634 各有 1、3、5、10 项。四个 `all_valid` 定理证明源与目标朝向一致、两球半径为正、框架列按原绕数对齐，且单位方向落在指定球冠时进入目标内部。将这些结果应用于球面覆盖使用的实际参数和索引，还需对齐两种球冠表示。[19 个源帽、目标球、绕数与 Lean 回执](notes/fourier-group00-same-corner.json)\n\n'
        h=(w/hand).read_text()
        if para not in h:
            sep='## 上一轮交接时的结果'
            assert h.count(sep)==1
            (w/hand).write_text(h.replace(sep,para+sep))
        paths=list(map(str,[*sources,hand]))
        for args in (['add','--',*paths],['diff','--cached','--check','--',*paths],
                     ['commit','--only','-qm','mub6: certify the 19 published same-corner chart transfers in the four Fourier records','--',*paths]):
            subprocess.run(['git',*args],cwd=w,check=True)

if __name__=='__main__':
    stage()
