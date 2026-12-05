from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,time
t,w,e=map(Path,sys.argv[1:4]);q=t.parent/'mub6-fourier-strict-20261203';p=q/'.lake/mub6-joint/work/package'
rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceFourierBound.lean');source=q/rel;original=(t/'snapshot/oq'/rel).read_text()
old='  have certified : (1:ℝ)/2 < ((estimate s : ℚ):ℝ) := by exact_mod_cast all_estimates n'
new='''  have rational_bound : (1:ℚ)/2 < estimate s := all_estimates n
  have certified : (1:ℝ)/2 < ((estimate s : ℚ):ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr rational_bound'''
snapshot_fixed=original.replace(old,new)
assert source.read_text()==snapshot_fixed
assert snapshot_fixed.count('    norm_num\n    <;> ring')==1
source.write_text(snapshot_fixed.replace('    norm_num\n    <;> ring','    norm_num\n    ring'))
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(key,targets):
    with (t/(key+'.log')).open('w') as f:
        rc=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*targets],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,flush=True)
    return rc
def graph_if_ready():
   if (t/'strict-qa-native-scgraph.exit').is_file():return
   if not (t/'color-six-accepted.json').is_file():return
   src=t/'sc175-color-proof/KernelAtlas/X/SC175/ColorCertificate'
   dest=q/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175/ColorCertificate';shutil.copytree(src,dest,dirs_exist_ok=True)
   shutil.copy2(t/'ColorReleased.lean',dest/'Released.lean')
   build('strict-qa-native-scgraph',['KernelAtlas.X.SC175.ColorCertificate.Released'])
if build('strict-qa-bound-pass3',['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceFourierBound']):sys.exit(1)
graph_if_ready()
for i in [2346,2569,2598,2634,2728]:
    build('strict-qa-physical-'+str(i),['MUB6Joint.FourierPilot.Seed'+str(i)+'Physical'])
    graph_if_ready()
