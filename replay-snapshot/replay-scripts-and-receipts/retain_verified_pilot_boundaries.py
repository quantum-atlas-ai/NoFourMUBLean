"""Track the three successive pilot boundary consumers using actual Lean outputs on the local branch."""
from pathlib import Path
import hashlib
import fcntl
import json
import re
import subprocess
import time

from continue_proofs_dec03 import w,t,strict,done

kit=Path('pursuits/mub6/formalization/joint')
mix=Path('MUB6Joint/Mixed')
notes=Path('pursuits/mub6/notes')
sp=strict/'.lake/mub6-joint/work/package'
qa=t/'group00-geometry-qa'
schema=t/'group00-source-t0'
prefix='MUB6Joint.MixedFourier.'
tasks=[
 ('pilot-cap-geometric-consumer',sp,notes/'fourier-group00-boundary-spheres.json','global_consumer',[
     ('Group00CapTransfers',t/'Group00CapTransfers.lean',['Pilot.greatest_with_cap_transfers'])],
  '四个种子的球面覆盖已直接用于全局定理 `greatest_with_cap_transfers`。该定理仍需各球冠的转移、完整种子与边球证书，以及 Tao 排除。'),
 ('pilot-physical-t0',qa,notes/'fourier-group00-same-corner.json','in_physical_coordinates',[
     ('PhysicalAffineCap',schema/mix/'PhysicalAffineCap.lean',['AffineCaps.physical_interior']),
     ('Group00T0',schema/mix/'Group00T0.lean',['AffineCaps.interiors'])],
  '联合定理 `AffineCaps.interiors` 已将这 19 个原球冠的 `Hits` 条件接到每个源球的真实半径，得到严格的目标内点和精确绕数等式。'),
 ('pilot-physical-reciprocal-pair',sp,notes/'fourier-group00-same-corner.json','mixed_atlas_transfers',[
     ('Group00Reciprocal',t/'Group00Reciprocal.lean',['Pilot.cap2346to2598','Pilot.cap2598to2346'])],
  '种子 2346 的第 11 帽及 2598 的第 4 帽已在所装入的四行混合图谱上分别给出对方种子的 `SeedTargetEHolds`。两定理使用该图谱的共同 Fourier 排除和 C1 参数。')]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ready(label):
    if label!='pilot-physical-t0':return done(label)
    return any(f.read_text().strip()=='0' and 'AffineCaps.interiors' in f.with_suffix('.log').read_text()
               for f in t.glob(label+'*.exit'))
def deliver(task):
    key,project,note,field,mods,paragraph=task
    records={}
    files={}
    for name,template,decls in mods:
        entry=mix/(name+'.lean')
        src=project/entry
        assert src.read_bytes()==template.read_bytes()
        obj=project/'.lake/build/lib/lean'/entry.with_suffix('.olean')
        trace=json.loads(obj.with_suffix('.trace').read_bytes())
        assert not trace['synthetic'] and obj.stat().st_size
        assert any(k==str(src.resolve()) for k,_ in trace['inputs'])
        log='\n'.join(x['message'] for x in trace['log'])
        audits={}
        for decl in decls:
            name_=prefix+decl
            match=re.search("'"+re.escape(name_)+r"' depends on axioms: \[([^\]]*)\]",log)
            assert match is not None,name_
            axioms=[a.strip() for a in match[1].split(',') if a.strip()]
            assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
            audits[name_]=axioms
        records[name]={'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':audits}
        files[kit/entry]=src.read_bytes()
    with (t/'local-delivery.lock').open('a') as guard:
        fcntl.flock(guard,fcntl.LOCK_EX)
        data=json.loads((w/note).read_bytes())
        if field in data:assert data[field]==records;return
        data[field]=records
        for rel,b in files.items():
            if (w/rel).exists():assert (w/rel).read_bytes()==b
            else:(w/rel).write_bytes(b)
        (w/note).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')
        hand=Path('pursuits/mub6/HANDOVER.md')
        text=(w/hand).read_text()
        marker='## 上一轮交接时的结果'
        assert text.count(marker)==1
        if field=='in_physical_coordinates':
            old='将这些结果应用于球面覆盖使用的实际参数和索引，还需对齐两种球冠表示。'
            assert text.count(old)==1
            text=text.replace(old,paragraph)
        else:
            text=text.replace(marker,paragraph+'[回执](notes/'+note.name+')\n\n'+marker)
        (w/hand).write_text(text)
        paths=list(map(str,[*files,note,hand]))
        title={'global_consumer':'consume the four actual sphere covers in the global maximum theorem',
               'in_physical_coordinates':'identify all 19 pilot T0 rows at their original physical cap radii',
               'mixed_atlas_transfers':'install the two reciprocal original Fourier caps in the mixed atlas'}[field]
        for args in (['add','--',*paths],['diff','--cached','--check','--',*paths],['commit','--only','-qm','mub6: '+title,'--',*paths]):
            subprocess.run(['git',*args],cwd=w,check=True)
    print('Retained',key,'on the local research branch',flush=True)
pending=list(tasks)
while pending:
    for task in list(pending):
        if ready(task[0]):
            deliver(task);pending.remove(task)
    if pending:time.sleep(25)
