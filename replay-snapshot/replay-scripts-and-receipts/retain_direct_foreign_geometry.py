from continue_proofs_dec03 import t,w,q,strict,done
from pathlib import Path
import hashlib,fcntl,subprocess,json,re,time
base=Path('pursuits/mub6');lib=base/'sources/no-four-mubs';joint=w/'.lake/mub6-joint/work/package';up=w/'.lake/mub6-upstream';sp=strict/'.lake/mub6-joint/work/package'
area='NoFourMUBs.KernelAtlas.X.SC175.';qn='QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.'
sci='MUB6Joint.MixedFourier.SourceTube.';sig='MUB6Joint.SideSigns.Pilot.'
rows=[
 ('fourier-source-tube-entire-real-domain',q,'',qn+'Affine',['QatlibOpenQuestions.MUB6.FourierTube.Group00.original_tubes'],'original_normal_fit'),
 ('fourier-fitting-in-original-frame',up,'lean','NoFourMUBs.X.SlabTube',['NoFourMUBs.X.tube_displacement'],'native_radii'),
 ('fourier-fitting-at-released-bars',up,'kernel_atlas/lean','KernelAtlas.X.SC175.DirectTube',[area+'DirectTube.at_tangent'],'native_radii'),
 ('fourier-source-affine-tangent-control',joint,'','MUB6Joint.Mixed.SourceTube',[sci+'fitted'],'matrix_fit'),
 ('fourier-source-group00-actual-admissible',joint,'','MUB6Joint.Mixed.FourPlaced',[sci+'original_four'],'matrix_fit'),
 ('fourier-source-group00-actual-ray-windows',joint,'','MUB6Joint.Mixed.FourPlacedWindows',[sci+'original_windows'],'matrix_fit'),
 ('fourier-source-group00-direct-exclusion',joint,'','MUB6Joint.Mixed.FourPlacedExclusion',[sci+'four_exclude'],'complete_four'),
 ('direct-original-seed-exclusion-all97',joint,'','MUB6Joint.Mixed.Direct97',[sci+'Complete.all_exclude'],'complete_97'),
 ('pilot-analytic-source-to-matched',sp,'','MUB6Joint.SideSigns.SourceBridge',[sig+'from_source_gram'],'source_matched_phase'),
 ('pilot-signs-actual-c1',sp,'','MUB6Joint.SideSigns.PilotNative',[sig+'matches_in_tube'],'source_matched_phase'),
 ('pilot-signs-actual-c1',sp,'','MUB6Joint.SideSigns.MatchedCharts',[sig+'chart_of_hadamards'],'source_matched_phase')]
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();markers={}
def retain(row):
 k,p,prefix,m,decls,phase=row
 f=Path(*m.split('.')).with_suffix('.lean');src=p/prefix/f;obj=p/'.lake/build/lib/lean'/f.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic'] and any(a==str(src.resolve()) for a,b in tr['inputs'])
 kit=(t/'fourier-tube-original-normal-data'/f.name if p==q else t/'pilot-signed-physical'/f if p==sp else t/'fourier-tube-original-geometry'/f.name)
 assert src.read_bytes()==kit.read_bytes()
 notes=base/('notes/fourier-group00-side-bounds.json' if p==sp else 'notes/fourier-normal-fits.json')
 dest=(f if p==q else lib/'sc175/direct-geometry'/prefix/f if p==up else base/'formalization/joint'/f)
 setup=json.loads((p/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts'];deps={}
 for n in re.findall(r'^(?:public )?import ((?:QatlibOpenQuestions|KernelAtlas|NoFourMUBs|MUB6Joint)\.[\w.]+)',src.read_text(),re.M):
  a=[p/path for yy in setup[n] for path in yy if path.endswith('.olean')];assert len(a)==1;deps[n]=h(a[0])
 out='\n'.join(xx['message'] for xx in tr['log']);audits={}
 for d in decls:
  a=re.search("'"+re.escape(d)+r"' depends on axioms: \[([^\]]+)\]",out,re.S)
  ax=[v.strip() for v in a[1].split(',')];assert set(ax)<={'propext','Classical.choice','Quot.sound'};audits[d]=ax
 with (t/'local-delivery.lock').open('a') as lk:
  fcntl.flock(lk,fcntl.LOCK_EX)
  rec=json.loads((w/notes).read_bytes());internal=rec.setdefault('compiled_consumers',{})
  if m in internal:return
  (w/dest).parent.mkdir(exist_ok=True,parents=True)
  if (w/dest).is_file():assert h(w/dest)==h(src)
  else:(w/dest).write_bytes(src.read_bytes())
  internal[m]={'stage':phase,'theorems':audits,'source_sha256':h(src),'olean_sha256':h(obj),'actual_imports':deps}
  (w/notes).write_text(json.dumps(rec,indent=2)+'\n')
  paths=list(map(str,[dest,notes]))
  if p==up:
   mat=lib/'materialize.py';text=(w/mat).read_text()
   instruction='''        if not native:
            direct = HERE / "sc175/direct-geometry"
            for module in sorted(direct.rglob("*.lean")):
                target_module = root / module.relative_to(direct)
                if target_module.exists():
                    raise FileExistsError(target_module)
                target_module.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(module, target_module)
'''
   insertion="        root.rename(target)"
   if instruction not in text:
    assert text.count(insertion)==1
    (w/mat).write_text(text.replace(insertion,instruction+insertion))
   paths.append(str(mat))
  for c in (['add','--',*paths],['diff','--cached','--check','--',*paths],['commit','--only','-qm','mub6: confirm '+m+' on its original numerical and geometric inputs','--',*paths]):subprocess.run(['git',*c],cwd=w,check=True)
while len(markers)<len(rows):
 for item in rows:
  if item[3] not in markers and done(item[0]):
   retain(item);markers[item[3]]=True
 if len(markers)<len(rows):time.sleep(15)
