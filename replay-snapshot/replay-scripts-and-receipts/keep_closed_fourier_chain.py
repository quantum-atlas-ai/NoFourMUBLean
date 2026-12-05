"""Publish only kernel-finished stages of the original Fourier exclusion to the local branch."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from continue_proofs_dec03 import done, env, t, w

up=t.parent/'mub6-intake-20261201/no-four'
pin='827b48379bf52fc0272654afe54f682f7eb77036'
kit=Path('pursuits/mub6/formalization/joint')
mix=Path('MUB6Joint/Mixed')
scalars=Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures')
receipt=Path('pursuits/mub6/notes/fourier-sc175-local-exclusion.json')
hand=Path('pursuits/mub6/HANDOVER.md')
joint=Path('.lake/mub6-joint/work/package')
providers=[
  ('original',w,w/'.lake/mub6-upstream',('sc175-bounded-all','fourier97-release','fourier97-global')),
  ('factored',t.parent/'mub6-factored-endpoint-20261203',t/'sc175-factored-release',
   ('factored-group00','factored-all97','factored-global97')),
  ('shared',t.parent/'mub6-shared-endpoint-20261203',t/'sc175-native-shared-geometry',
   ('shared-group00','shared-all97','shared-global97'))]
modules=['FourierGroup00','Fourier97','FourierCoverage']
declarations=['MUB6Joint.MixedFourier.group00_excludes','MUB6Joint.MixedFourier.released_excludes',
              'MUB6Joint.MixedFourier.Released.greatest']
headers=['四个原包络的无条件 SC175 局部排除','97 个原包络的无条件 SC175 局部排除','97 项局部排除在全局覆盖中的调用']
details=[
    '四个有理数见证的整包络已调用真实半径定理。结论适用于包络内每个满足 Hadamard 条件的相位代表。',
    '在冻结表的全部 97 个位置，`released_excludes` 已将原仿射包络送入同一个已验证的 SC175 排除定理。',
    '全局消费者把这 97 个结果写入原种子编号并通过内核。完整六维上界仍需 97 个 C1、其余种子及边球、边界转移和 Tao 排除。']
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()

def native_art(project,module):
    f=project/'.lake/build/lib/lean'/Path(*module.split('.')).with_suffix('.olean')
    tr=json.loads(f.with_suffix('.trace').read_bytes())
    assert f.is_file() and f.stat().st_size
    return f,tr

def input_art(project,module,imported):
    path=project/'.lake/build/ir'/Path(*module.split('.')).with_suffix('.setup.json')
    items=json.loads(path.read_bytes())['importArts'][imported]
    hits=[project/f for group in items for f in group if f.endswith('.olean')]
    assert len(hits)==1
    return hits[0]

def stage(level,provider):
    tag,root,native,_=provider
    p=root/joint
    mod='MUB6Joint.Mixed.'+modules[level]
    obj,tr=native_art(p,mod)
    assert not tr['synthetic'],mod
    logs='\n'.join(x['message'] for x in tr['log'])
    name=declarations[level]
    m=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",logs)
    assert m is not None,mod
    axioms=[a.strip() for a in m[1].split(',') if a.strip()]
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    outputs={}
    def assign(rel,f):
        if rel in outputs:assert outputs[rel]==f.read_bytes(),rel
        outputs[rel]=f.read_bytes()
    input_source=p/mix/(modules[level]+'.lean')
    assign(kit/mix/input_source.name,input_source)
    meta={'provider':tag,'module':mod,'theorem':name,'source_sha256':sha(input_source),'olean_sha256':sha(obj),'axioms':axioms}
    if level==0:
        actual=p/mix/'FourierSC175.lean'
        assert 'import NoFourMUBs.X.Radius0175\n' in actual.read_text()
        assign(kit/mix/actual.name,actual)
        radius=native/'lean/NoFourMUBs/X/Radius0175.lean'
        frozen=subprocess.check_output(['git','-C',str(up),'show',pin+':lean/NoFourMUBs/X/Radius0175.lean'])
        assert radius.read_bytes()==frozen
        radname='NoFourMUBs.X.Radius0175'
        meta['radius_source_sha256']=sha(radius)
        meta['radius_imported_olean_sha256']=sha(input_art(p,'MUB6Joint.Mixed.FourierSC175',radname))
        assert sha(input_art(p,mod,'MUB6Joint.Mixed.FourierSC175'))==sha(native_art(p,'MUB6Joint.Mixed.FourierSC175')[0])
        assert (w/scalars/'Group00.lean').read_bytes()==(root/scalars/'Group00.lean').read_bytes()
        meta['seed_ids']=[2346,2569,2598,2634]
    elif level==1:
        gen=t/'generated-97-candidate'
        expected=[f'Group{i:02}.lean' for i in range(25)]+['Whole.lean']
        files={}
        for file in expected:
            f=root/scalars/file
            assert f.read_bytes()==(gen/file).read_bytes(),file
            assign(scalars/file,f);files[file]=sha(f)
        assert input_source.read_bytes()==(t/'Fourier97.lean').read_bytes()
        meta['source_table_sha256']=files
    else:
        generated=t/'verified-global-chart-sources';generated.mkdir(exist_ok=True)
        subprocess.run([sys.executable,'-B',w/'pursuits/mub6/experiments/export_fourier_chart_rows.py',generated],
                       check=True,cwd=w,env=env)
        for i in range(25):
            f=p/mix/'ChartRows'/f'Group{i:02}.lean'
            assert f.read_bytes()==(generated/f.name).read_bytes(),f
            assign(kit/mix/'ChartRows'/f.name,f)
        assert input_source.read_bytes()==(t/'FourierCoverage.lean').read_bytes()
        meta['conditional_fields']=['matched charts','other 2678 seed certificates','edge ball','seed/edge boundary cover and transfers','Tao']
    with (t/'local-delivery.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        ledger=json.loads((w/receipt).read_bytes()) if (w/receipt).exists() else {'upstream':pin,'toolchain':(w/'lean-toolchain').read_text().strip(),'stages':{}}
        if name in ledger['stages']:return
        if level:assert declarations[level-1] in ledger['stages']
        for rel,data in outputs.items():
            dst=w/rel;dst.parent.mkdir(parents=True,exist_ok=True)
            if dst.exists():assert dst.read_bytes()==data,dst
            else:dst.write_bytes(data)
        ledger['stages'][name]=meta
        (w/receipt).write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
        entry=headers[level]+'已通过 Lean。'+details[level]+'[源码、对象与公理审计](notes/fourier-sc175-local-exclusion.json)\n\n'
        old=(w/hand).read_text();marker='## 上一轮交接时的结果';assert old.count(marker)==1
        (w/hand).write_text(old.replace(marker,entry+marker))
        ps=list(map(str,[*outputs,hand,receipt]))
        for args in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: retain the kernel-verified '+mod+' consumer','--',*ps]):
            subprocess.run(['git',*args],cwd=w,check=True)
    print('Verified local delivery',name,flush=True)

for level in range(3):
    while True:
        selected=next((p for p in providers if done(p[3][level])),None)
        if selected:break
        time.sleep(30)
    stage(level,selected)
