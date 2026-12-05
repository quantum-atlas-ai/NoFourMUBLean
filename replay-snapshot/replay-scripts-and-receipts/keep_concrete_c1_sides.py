"""Keep each original pair of side-sign bounds as its two signed boxes pass the kernel."""
import fcntl
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path
from continue_proofs_dec03 import t,w,done

small=t/'group00-geometry-qa'
src=Path('MUB6Joint/SideSigns')
kit=Path('pursuits/mub6/formalization/joint')
generator=Path('pursuits/mub6/experiments/export_fourier_side_bounds.py')
note=Path('pursuits/mub6/notes/fourier-group00-side-bounds.json')
hand=Path('pursuits/mub6/HANDOVER.md')
cache=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()

def preserve(seed):
    parts={};files={generator:(t/'sign-source-dec04'/generator.name).read_bytes()}
    for side in ['Right','Lower']:
        name=f'Seed{seed}{side}';rel=src/(name+'.lean');f=small/rel
        repro=t/'sign-source-dec04/generated'/rel.name
        assert repro.read_bytes()==f.read_bytes()
        obj=small/'.lake/build/lib/lean'/rel.with_suffix('.olean')
        rec=json.loads(obj.with_suffix('.trace').read_bytes());decl='MUB6Joint.SideSigns.'+name+'.bound'
        assert not rec['synthetic'] and any(k==str(f.resolve()) for k,v in rec['inputs'])
        assert sha(obj)==sha(cache/rec['outputs']['o'][0])
        log='\n'.join(msg['message'] for msg in rec['log'])
        hit=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",log);assert hit
        axioms=[x.strip() for x in hit[1].split(',')];assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
        setup=json.loads((small/'.lake/build/ir'/rel.with_suffix('.setup.json')).read_bytes())
        imports=setup['importArts']; group='QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00'
        assert group in imports and 'MUB6Joint.SideSigns.Bounds' in imports
        unit=next(x for names in imports[group] for x in names if x.endswith('.olean'))
        parts[side]={'theorem':decl,'modes':24,'coordinates':13,'lower_bound':'1/20',
                     'source_sha256':sha(f),'olean_sha256':sha(obj),'enclosure_object_sha256':sha(small/unit),'axioms':axioms}
        files[kit/rel]=f.read_bytes()
    with (t/'local-delivery.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        d=json.loads((w/note).read_bytes()) if (w/note).is_file() else {
            'atlas_sha256':'33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf',
            'toolchain':(small/'lean-toolchain').read_text().strip(),'generator':str(generator),
            'scope':'Strict lower bound on the signed 24-mode sine expression across each full source coordinate box.',
            'seeds':{}}
        if str(seed) in d['seeds']:assert d['seeds'][str(seed)]==parts;return
        for rel,data in files.items():
            if (w/rel).exists():assert (w/rel).read_bytes()==data,rel
            else:(w/rel).write_bytes(data)
        d['seeds'][str(seed)]=parts
        (w/note).write_text(json.dumps(d,indent=2)+'\n')
        head='四个 Fourier 种子的侧块定向检查中，'
        ids='、'.join(str(n) for n in sorted(map(int,d['seeds'])))
        text=head+f'种子 {ids} 的右侧和下侧已经通过内核。每侧的 24 项有向正弦和在 4 个切向坐标和 9 个法向坐标的整个误差盒上严格大于 `1/20`。两个侧块使用相反的定向。逐种子的物理 Gram 解和 C1 匹配仍要接合。[原始角度导出、内核声明和公理闭包](notes/fourier-group00-side-bounds.json)'
        path=w/hand;old=path.read_text()
        if head in old:old=re.sub(re.escape(head)+r'[^\n]*',lambda _:text,old)
        else:old=old.replace('## 上一轮交接时的结果',text+'\n\n## 上一轮交接时的结果')
        path.write_text(old)
        paths=list(map(str,[*files,note,hand]))
        for args in (['add','--',*paths],['diff','--cached','--check','--',*paths],
                     ['commit','--only','-qm',f'mub6: verify both original 24-mode side bounds for Fourier seed {seed}','--',*paths]):
            subprocess.run(['git',*args],cwd=w,check=True)
        print('Kept both signed source bounds for',seed,flush=True)
for seed in [2346,2569,2598,2634]:
    while not done(f'source-signs-{seed}'): time.sleep(20)
    preserve(seed)
