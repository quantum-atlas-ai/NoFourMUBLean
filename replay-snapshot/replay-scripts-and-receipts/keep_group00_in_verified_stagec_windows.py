from continue_proofs_dec03 import t,w,done
from pathlib import Path
import json,hashlib,re,fcntl,subprocess,sys,time
flags=['stagec-hadamard-displacement','stagec-original-phase-admissibility','fourier-group00-to-actual-stagec-windows']
base=Path('pursuits/mub6');lib=base/'sources/no-four-mubs';mat=lib/'materialize.py';geo=w/'.lake/mub6-upstream';joint=w/'.lake/mub6-joint/work/package';st=t/'group00-actual-stagec-windows'
receipt=base/'notes/fourier-group00-stagec-physical-windows.json';hand=base/'HANDOVER.md'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
while not all(done(k) for k in flags):time.sleep(20)
spec=[
    (geo,Path('lean'),'NoFourMUBs.X.SlabDisplacement',['NoFourMUBs.X.admissible_displacement'],'NoFourMUBs.X.Main'),
    (geo,Path('kernel_atlas/lean'),'KernelAtlas.X.SC175.PilotPlacement',['NoFourMUBs.KernelAtlas.X.SC175.PilotPlacement.at_radius'],'KernelAtlas.X.SC175.Sigma'),
    (joint,Path('.'),'MUB6Joint.Mixed.Group00Windows',['MUB6Joint.MixedFourier.group00_admissible','MUB6Joint.MixedFourier.group00_windows'],'MUB6Joint.Mixed.FourierGroup00Bounds')]
files={};rows={}
for p,prefix,m,names,anchor in spec:
    f=Path(*m.split('.'));s=p/prefix/f.with_suffix('.lean');obj=p/'.lake/build/lib/lean'/f.with_suffix('.olean')
    assert s.read_bytes()==(st/s.name).read_bytes()
    tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(s.resolve()) for k,v in tr['inputs'])
    out='\n'.join(v['message'] for v in tr['log']);audits={}
    for n in names:
        a=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]+)\]",out);ax=[x.strip() for x in a[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'}
        audits[n]=ax
    setup=json.loads((p/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts']
    objs=[p/x for ys in setup[anchor] for x in ys if x.endswith('.olean')];assert len(objs)==1
    axes={'source_sha256':sha(s),'olean_sha256':sha(obj),'audits':audits,'anchor':anchor,'anchor_olean_sha256':sha(objs[0])}
    if p==joint:
        for n,owner in [('KernelAtlas.X.SC175.PilotPlacement',geo),('KernelAtlas.X.SC175.PilotSlabBars',geo)]:
            y=[p/x for ys in setup[n] for x in ys if x.endswith('.olean')];assert len(y)==1 and sha(y[0])==sha(owner/'.lake/build/lib/lean'/Path(*n.split('.')).with_suffix('.olean'))
            axes.setdefault('imported_original_geometry',{})[n]=sha(y[0])
    rows[m]=axes
    export=(base/'formalization/joint'/f.with_suffix('.lean')) if p==joint else lib/'sc175'/s.name
    files[export]=s.read_bytes()
while not (w/lib/'sc175/PilotSlabBars.lean').exists():time.sleep(15)
with (t/'local-delivery.lock').open('a') as lk:
    fcntl.flock(lk,fcntl.LOCK_EX)
    for r,data in files.items():
        if (w/r).exists():assert (w/r).read_bytes()==data,r
        else:(w/r).write_bytes(data)
    s=(w/mat).read_text();a='for source in ("PilotSlabs.lean", "PilotSlabBars.lean"):';b='for source in ("PilotSlabs.lean", "PilotSlabBars.lean", "PilotPlacement.lean"):'
    assert s.count(a)==1;s=s.replace(a,b)
    line='                    shutil.copy2(HERE / "sc175" / source, root / "kernel_atlas/lean/KernelAtlas/X/SC175")'
    assert s.count(line)==1
    (w/mat).write_text(s.replace(line,line+'\n                shutil.copy2(HERE / "sc175/SlabDisplacement.lean", root / "lean/NoFourMUBs/X")'))
    fresh=t/'four-source-admissible-reproduction'
    if not fresh.exists():subprocess.run([sys.executable,'-B',w/mat,'--joint','--split-sc175',fresh],cwd=w,check=True)
    for p,prefix,m,_,_ in spec[:2]:
        rel=prefix/Path(*m.split('.')).with_suffix('.lean');assert (fresh/rel).read_bytes()==(p/rel).read_bytes()
    record={'source':'827b48379bf52fc0272654afe54f682f7eb77036','toolchain':(geo/'lean-toolchain').read_text().strip(),'seed_ids':[2346,2569,2598,2634],'root_coordinates':[[0,b] for b in (0,1,2,8)],
        'scope':'For a Hadamard in each original physical enclosure, construct an equivalent representative with an admissible SC175 perturbation. In each specified window classify every normalized phase against that same representative as rejected, or supported by an original physical label.',
        'ambient_hypotheses':['input belongs to the published rational affine tube','input is Hadamard','ray lies in a listed phase window and its normalized cube'],
        'certificates_required_from_caller':[],'complete_quartet_exclusion':False,'modules':rows}
    (w/receipt).write_text(json.dumps(record,indent=2)+'\n')
    para='四个 Fourier 包络已接入同一输入矩阵的 SC175 相位分类。`group00_admissible` 为每个包络中的 Hadamard 构造等价代表及满足四项原界的扰动。`group00_windows` 对四个已验相位子区中的每个归一化相位，给出该代表上的排除或一个原始标签。两个定理均不要求调用者提供证书，整球的 quartet 排除仍需剩余分片及物理边检查。[定理与回执](notes/fourier-group00-stagec-physical-windows.json)\n\n'
    h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
    if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
    ps=list(map(str,[*files,mat,receipt,hand]))
    for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: classify real rays of the four original Fourier enclosures in native SC175 windows','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
