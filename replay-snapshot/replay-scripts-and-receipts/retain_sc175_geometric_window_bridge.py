from pathlib import Path
import fcntl,hashlib,json,re,subprocess,sys,time
from continue_proofs_dec03 import t,w,e,env,build,done,call
geo=t/'sc175-native-shared-geometry';num=t/'sc175-light-qa';base=Path('pursuits/mub6')
parent=base/'sources/no-four-mubs';gen=parent/'materialize_sc175_windows.py';lib=parent/'sc175/window-geometry'
note=base/'notes/sc175-geometric-window-replay.json';hand=base/'HANDOVER.md'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def row(key,module,suffix,numeric,expected_receipt):
    assert done(key)
    name=Path(*module.split('.'));src=geo/name.with_suffix('.lean');obj=geo/'.lake/build/lib/lean'/name.with_suffix('.olean')
    tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(k==str(src.resolve()) for k,v in tr['inputs'])
    fqn='NoFourMUBs.KernelAtlas.X.SC175.'+suffix;msg='\n'.join(v['message'] for v in tr['log']);m=re.search("'"+re.escape(fqn)+r"' depends on axioms: \[([^\]]*)\]",msg)
    ax=[v.strip() for v in m[1].split(',')];assert set(ax)=={'propext','Classical.choice','Quot.sound'}
    setup=json.loads((geo/'.lake/build/ir'/name.with_suffix('.setup.json')).read_bytes())['importArts']
    arts=[geo/x for a in setup[numeric] for x in a if x.endswith('.olean')]
    assert len(arts)==1 and sha(arts[0])==expected_receipt
    with (t/'local-delivery.lock').open('a') as lk:
        fcntl.flock(lk,fcntl.LOCK_EX)
        release=w/lib/name.with_suffix('.lean');release.parent.mkdir(parents=True,exist_ok=True)
        if release.exists():assert release.read_bytes()==src.read_bytes()
        else:release.write_bytes(src.read_bytes())
        fresh=t/('sc175-continuous-source-reconstruction' if module=='SC175Consumer' else 'sc175-33-continuous-source-reconstruction')
        if not fresh.exists():subprocess.run([sys.executable,'-B',w/gen,fresh],cwd=w,check=True)
        fg=fresh/'geometry';fn=fresh/'sc175-light-qa'
        assert (fg/name.with_suffix('.lean')).read_bytes()==src.read_bytes()
        assert (fn/'sc175-owned.toml').read_bytes()==(num/'sc175-owned.toml').read_bytes()
        assert json.loads((fg/'lake-manifest.json').read_bytes())==json.loads((geo/'lake-manifest.json').read_bytes())
        from tomllib import loads
        cfg=loads((fg/'lakefile.toml').read_text());assert cfg['defaultTargets']==['SC175Consumer']
        roots=set(next(z['roots'] for z in cfg['lean_lib'] if z['name']=='KernelAtlasGeometry'))
        actual=set();sources={};numeric_count=0
        for n in setup:
            rel=Path(*n.split('.')).with_suffix('.lean')
            for prefix in [Path('kernel_atlas/lean'),Path('lean'),Path('lean/Step1Gen/lean'),Path('.')]:
                f=geo/prefix/rel
                if f.is_file():
                    assert f.read_bytes()==(fg/prefix/rel).read_bytes(),n
                    sources[n]=sha(f)
                    if prefix==Path('kernel_atlas/lean'):actual.add(n)
                    break
            else:
                if n.startswith('KernelAtlas.'):
                    assert (fn/rel).read_bytes()==(num/rel).read_bytes(),n
                    numeric_count+=1
        assert roots==actual,(roots,actual)
        summary=json.loads((w/note).read_bytes()) if (w/note).exists() else {'pinned_source':'827b48379bf52fc0272654afe54f682f7eb77036','toolchain':(geo/'lean-toolchain').read_text().strip(),'materializer':str(gen),'moved_arithmetic_declarations':975,'windows':{}}
        if module in summary['windows']:return
        summary['windows'][module]={'theorem':fqn,'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':ax,'arithmetic_module':numeric,'actual_imported_olean_sha256':sha(arts[0]),'numeric_source_modules_in_setup':numeric_count,'geometry_sources_reproduced':sources,
            'domain':'Each source window and normalized real phases; the Stage C operator and geometric parameters obey the original published bounds.'}
        (w/note).write_text(json.dumps(summary,indent=2)+'\n')
        para=('原密集分片 (0,4) 的 5,107 个提示词已经接入连续几何。Lean 读取独立算术工程中同一个编译对象，在完整几何工程核验了 `Continuous.covered04`。'
              if module=='SC175Consumer' else '33 个已核准的 SC175 算术分片已经共同用于连续相位覆盖。统一定理 `Windows33.covered` 在 33 个原始坐标上直接调用整组 `Windows33.checked`。')
        para+='几何定理通过三公理审计，从本地归档重建的几何源码与受测版本逐字相同。[重建入口](sources/no-four-mubs/materialize_sc175_windows.py) · [输入与审计](notes/sc175-geometric-window-replay.json)\n\n'
        h=(w/hand).read_text();mark='## 上一轮交接时的结果';assert h.count(mark)==1
        if para not in h:(w/hand).write_text(h.replace(mark,para+mark))
        files=list(map(str,[gen,lib/name.with_suffix('.lean'),note,hand]))
        for c in (['add','--',*files],['diff','--cached','--check','--',*files],['commit','--only','-qm','mub6: connect '+('the original 5107-word dense slab' if module=='SC175Consumer' else '33 original integer slabs')+' to native continuous SC175 geometry','--',*files]):subprocess.run(['git',*c],cwd=w,check=True)
        print(module, len(sources), numeric_count,flush=True)
if __name__=='__main__':
    orig=json.loads((t/'shared-geometry-source-binding.json').read_bytes())
    row('shared-slab-geometry','SC175Consumer','Continuous.covered04',orig['module'],orig['imported_object_sha256'])
    while not done('sc175-continuous-cohort-Windows33'):time.sleep(20)
    n='KernelAtlas.SC175Replay.Windows33'
    row('sc175-continuous-cohort-Windows33','SC175Consumer.Windows33','ReplayWindows.Windows33.covered',n,sha(num/'.lake/build/lib/lean'/Path(*n.split('.')).with_suffix('.olean')))
