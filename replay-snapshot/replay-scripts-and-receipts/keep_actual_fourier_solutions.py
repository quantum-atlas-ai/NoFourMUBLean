"""Retain only accepted original center and side-germ proofs and source-matched inputs."""
from pathlib import Path
from continue_proofs_dec03 import t,w,q,done
import fcntl,hashlib,json,re,subprocess,sys,time
qa=t/'group00-geometry-qa';kit=Path('pursuits/mub6/formalization/joint')
base='QatlibOpenQuestions.OpenQuestions.MUB6.';mix='MUB6Joint.Mixed.'
ids=(2346,2569,2598,2634)
center=base+'FourierPilotPhysicalCenters';sides=mix+'Group00Germs';germs=mix+'Group00PhysicalGerms'
note=Path('pursuits/mub6/notes/fourier-group00-physical-solutions.json');hand=Path('pursuits/mub6/HANDOVER.md')
rootnote=json.loads((w/'pursuits/mub6/notes/fourier-group00-center-roots.json').read_bytes())
axi={'propext','Classical.choice','Quot.sound'}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def rel(n):return Path(*n.split('.')).with_suffix('.lean')
def out(n):return (kit if n.startswith('MUB6Joint.') else Path())/rel(n)
sroot='MUB6Joint.MixedFourier.PilotGerms.'
def record(p,n,names,allowed):
    f=rel(n);src=p/f;obj=p/'.lake/build/lib/lean'/f.with_suffix('.olean')
    tr=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not tr['synthetic'] and any(k==str(src.resolve()) for k,v in tr['inputs'])
    msgs='\n'.join(s['message'] for s in tr['log']);audits={}
    for decl in names:
        m=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]+)\]",msgs)
        assert m,decl
        ax=[a.strip() for a in m[1].split(',')];assert set(ax)==axi;audits[decl]=ax
    setup=json.loads((p/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts']
    todo=[n];seen={};staged={}
    while todo:
        m=todo.pop()
        if m in seen:continue
        src1=p/rel(m);release=w/out(m)
        if not release.exists() or release.read_bytes()!=src1.read_bytes():
            assert m in allowed,m
            if release.exists() and m==base+'SeedAtlasSideGerm':
                assert src1.read_text().replace('/-- The unique side solution through the strict interior of a checked source box varies analytically. -/\ntheorem germ_in_tube','private theorem germ_in_tube')==release.read_text()
            staged[out(m)]=src1.read_bytes()
        seen[m]=sha(src1)
        todo+=re.findall(r'^(?:public )?import ((?:QatlibOpenQuestions|MUB6Joint)\.[\w.]+)',src1.read_text(),re.M)
    records={}
    for i in ids:
        m=base+'CenterAtlasBatch.Record'+str(i)
        paths=[p/x for g in setup[m] for x in g if x.endswith('.olean')]
        assert len(paths)==1 and seen[m]==rootnote['records'][str(i)]['source_sha256']
        records[str(i)]={'source_sha256':seen[m],'imported_olean_sha256':sha(paths[0])}
    return {'module':n,'source_sha256':sha(src),'olean_sha256':sha(obj),'audits':audits,
        'records':records,'project_dependency_sources':seen},staged
def deliver(spec,para,msg):
    with (t/'local-delivery.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        d=json.loads((w/note).read_bytes()) if (w/note).is_file() else {'upstream':rootnote['upstream'],'atlas_sha256':rootnote['atlas_sha256'],'toolchain':'leanprover/lean4:v4.35.0','checks':{}}
        changed=set()
        for p,n,decls,allow in spec:
            v,staged=record(p,n,decls,allow)
            for f,b in staged.items():
                (w/f).parent.mkdir(parents=True,exist_ok=True)
                (w/f).write_bytes(b);changed.add(f)
            d['checks'][n]=v
        (w/note).write_text(json.dumps(d,indent=2)+'\n');changed.add(note)
        h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
        if para not in h:(w/hand).write_text(h.replace(mark,para+'\n\n'+mark));changed.add(hand)
        files=sorted(str(x) for x in changed)
        for args in (['add','--',*files],['diff','--cached','--check','--',*files]):
            subprocess.run(['git',*args],cwd=w,check=True)
        if subprocess.run(['git','diff','--cached','--quiet','--',*files],cwd=w).returncode:
            subprocess.run(['git','commit','--only','-qm',msg,'--',*files],cwd=w,check=True)
if 'near' not in sys.argv:
    assert done('fourier-four-physical-center-completions') and done('pilot-analytic-centers')
    deliver([(q,center,['QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot.center'+str(i) for i in ids],{center}),
        (qa,sides,[sroot+v+str(i) for i in ids for v in ('horizontal','vertical')],{sides,base+'SeedAtlasSideGerm'})],
        '四个 Fourier 种子的原始中心闭球已经给出完整的六阶复 Hadamard 矩阵。Lean 核验了每个元素的模为一、左右 Gram 矩阵均为六倍单位阵，以及八个有向侧解在中心邻域的解析性。[十二个定理及输入回执](notes/fourier-group00-physical-solutions.json)',
        'mub6: complete four original Hadamard centers and verify their eight analytic sides')
else:
    while not done('fourier-four-physical-source-germs'):time.sleep(20)
    deliver([(qa,germs,[sroot+'physical'+str(i) for i in ids],{germs})],
        '对四个原中心的任意仿射参数框架，Lean 已构造通过两侧原盒的连续六阶复 Hadamard 矩阵族。结论在零点的一个邻域内成立，整颗发布半径内的延拓仍待证明。[定理与审计](notes/fourier-group00-physical-solutions.json)',
        'mub6: realize four local physical Hadamard families in their source affine coordinates')
