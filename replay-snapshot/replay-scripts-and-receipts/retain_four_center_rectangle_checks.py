"""Bind concrete full phase boxes, margins and quantitative phase lifts only at passed stages."""
from pathlib import Path
import fcntl,hashlib,json,re,subprocess,time
from continue_proofs_dec03 import t,w,done
qa=t/'group00-geometry-qa';base=Path('pursuits/mub6');kit=base/'formalization/joint'
st=t/'four-center-rectangles';rg=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
receipt=base/'notes/fourier-group00-center-enclosures.json';hand=base/'HANDOVER.md'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
seeds=(2346,2569,2598,2634)
def native(m):
    r=Path(*m.split('.')).with_suffix('.lean');f=qa/r;obj=qa/'.lake/build/lib/lean'/r.with_suffix('.olean')
    tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(f.resolve()) for k,v in tr['inputs'])
    setup=json.loads((qa/'.lake/build/ir'/r.with_suffix('.setup.json')).read_bytes())['importArts']
    logs='\n'.join(x['message'] for x in tr['log'])
    return f,obj,setup,logs
def task(kind,modules,stage,decls,scope,para):
    if not all(done(k) for k in stage):return False
    files={};proofs=[]
    for m,ds in zip(modules,decls):
        f,obj,setup,msgs=native(m);rel=f.relative_to(qa)
        assert f.read_bytes()==(st/f.name).read_bytes()
        files[(kit/rel if m.startswith('MUB6Joint.') else rel)]=f.read_bytes()
        audits={}
        for d in ds:
            v=re.search("'"+re.escape(d)+r"' depends on axioms: \[([^\]]+)\]",msgs);assert v,(kind,m,d)
            a=[x.strip() for x in v[1].split(',')];assert set(a)<={'propext','Classical.choice','Quot.sound'}
            audits[d]=a
        inputs={}
        for x in re.findall(r'^(?:public )?import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)',f.read_text(),re.M):
            y=Path(*x.split('.')).with_suffix('.lean')
            paths=[qa/q for group in setup[x] for q in group if q.endswith('.olean')]
            assert len(paths)==1 and sha(paths[0])==sha(qa/'.lake/build/lib/lean'/y.with_suffix('.olean'))
            inputs[x]={'source_sha256':sha(qa/y),'olean_sha256':sha(paths[0])}
        proofs.append({'module':m,'source_sha256':sha(f),'olean_sha256':sha(obj),'audits':audits,'direct_project_imports':inputs})
    with (t/'local-delivery.lock').open('a') as lk:
        fcntl.flock(lk,fcntl.LOCK_EX)
        d=json.loads((w/receipt).read_bytes()) if (w/receipt).is_file() else {
            'source':'827b48379bf52fc0272654afe54f682f7eb77036','toolchain':(qa/'lean-toolchain').read_text().strip(),'stages':{}}
        if kind in d['stages']:return True
        d['stages'][kind]={'scope':scope,'objects':proofs}
        for rel,b in files.items():
            o=w/rel
            if o.exists() and rel!=rg/'SeedAtlasCenterGauge.lean':assert o.read_bytes()==b,rel
            o.parent.mkdir(parents=True,exist_ok=True);o.write_bytes(b)
        (w/receipt).write_text(json.dumps(d,indent=2)+'\n')
        s=(w/hand).read_text();mark='## 上一轮交接时的结果';assert s.count(mark)==1
        para+='[数据与内核回执](notes/fourier-group00-center-enclosures.json)\n\n'
        if para not in s:(w/hand).write_text(s.replace(mark,para+mark))
        ps=list(map(str,[*files,receipt,hand]))
        for cmd in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: '+scope,'--',*ps]):
            subprocess.run(['git',*cmd],cwd=w,check=True)
    print(kind,flush=True);return True
ns='MUB6Joint.PilotBox.';spec=[('calibrated_outward_margins',[ns+'Margins'],['four-original-outward-phase-margins'],[
    ['MUB6Joint.MixedFourier.Group00Scalars.margin'+str(i) for i in seeds]],'certify uniform center and tangent tolerances inside the four original normal budgets',
    '四个原种子的精确标量余量均容纳中心误差 2⁻¹⁸ 和切向误差 1/1024，半径和最终法向预算分别保持原值。这项结论只涉及误差分配。')]
for k in seeds:
    n=str(k)
    spec.append(('rectangles_'+n,[ns+'Core',ns+'Seed'+n],['fourier-original-rectangle-sound','fourier-original-rectangles-'+n],[[ns+'encloses'],[ns+'Seed'+n+'.physical']],
        'enclose all 36 actual complex center entries of Fourier seed '+n,
        '种子 '+n+' 的两个原始侧盒已推出全部 36 个复矩阵条目的实、虚部二进有理数包络，每个坐标的误差上界为 2⁻²⁶。'))
    spec.append(('polar_'+n,['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge',ns+'Gauge',ns+'Gauge'+n],['source-matrix-gauge-parametric','original-four-quantitative-gauge','original-physical-phase-gauge-'+n],
        [[],[ns+'Gauge.center'],[ns+'Seed'+n+'.center_gauge']],'bind the actual physical polar lift to the stored horizontal phases at seed '+n,
        '种子 '+n+' 的真实相位升维已在原始存储分支上接合。Lean 证明水平投影与原有理相位矩阵的 Frobenius 距离至多 2⁻¹⁸。'))
pending=list(spec)
while pending:
    for x in list(pending):
        if task(*x):pending.remove(x)
    if pending:time.sleep(25)
