"""Continue the same authentic 144 local subL checks once the formerly OOM-prone dense cell passes."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,time
t,e=map(Path,sys.argv[1:3]);q=t/'sc175-light-qa';native=t/'sc175-factored-release';name='KernelAtlas.X.SC175.Subslabs.'
while not (t/'sc175-light-physical-cell04.exit').is_file():time.sleep(4)
assert int((t/'sc175-light-physical-cell04.exit').read_text())==0
assert "sub2_0_4' depends on axioms:" in (t/'sc175-light-physical-cell04.log').read_text()
release=native/'kernel_atlas/lean/KernelAtlas/X/SC175';local=q/'KernelAtlas/X/SC175';objects=q/'.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs';dense=json.loads((t/'sc175-concat-fingerprints.json').read_bytes())
def copy(src,dst):
 if dst.exists():assert dst.read_bytes()==src.read_bytes(),dst
 else:dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
cells=[]
for f in sorted((release/'Subslabs').glob('Cell*.lean')):
 cell=f.stem;words=len(json.loads((t/'sc175-partitions'/(cell+'.json')).read_bytes())['words']);cells.append((words,cell))
 if cell in ['Cell00_01','Cell00_04']:continue
 if cell in dense:
  for folder in ['HintParts','PhysicalParts']:
   for src in (release/folder/cell).glob('*.lean'):copy(src,local/folder/cell/src.name)
  copy(release/'HintData'/f.name,local/'HintData'/f.name);copy(f,local/'Subslabs'/f.name)
 else:
  a,b=map(int,cell[4:].split('_'));code=f.read_text();decl=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}'
  data='import Lean.Elab.Command\n'+code+'\n#print axioms '+decl+'\nrun_cmd do\n  for ax in ← Lean.collectAxioms '+chr(96)*2+decl+' do\n    unless #['+', '.join(chr(96)*2+x for x in ['propext','Classical.choice','Quot.sound'])+'].contains ax do\n      throwError "unexpected axiom {ax}"\n'
  (local/'Subslabs'/f.name).write_text(data)
assert len(cells)==144
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def verified(cell):
 obj=objects/(cell+'.olean');trace=obj.with_suffix('.trace');src=local/'Subslabs'/(cell+'.lean')
 if not obj.is_file() or not trace.is_file():return None
 info=json.loads(trace.read_bytes());a,b=map(int,cell[4:].split('_'));decl=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}'
 msg=' '.join(s['message'] for s in info['log']);m=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",msg,re.S)
 if info['synthetic'] or not m:return None
 axs=[a.strip() for a in m[1].split(',')];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
 return {'theorem':decl,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest(),'axioms':axs}
def save():
 receipt={};bywords=dict((n,words) for words,n in cells)
 for f in objects.glob('Cell*.olean'):
  info=verified(f.stem)
  if info:receipt[f.stem]=dict(words=bywords[f.stem],**info)
 tmp=t/'sc175-light-cell-receipt.writing';tmp.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n');os.replace(tmp,t/'sc175-light-cell-receipt.json')
 return len(receipt)
print('Continuing from',save(),'independently audited numerical cells',flush=True)
pending=[cell for _,cell in sorted(cells) if not verified(cell)]
for start in range(0,len(pending),6):
 batch=pending[start:start+6];key='sc175-light-cells-'+batch[0]
 with (t/(key+'.log')).open('w') as out:
    rc=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*[name+x for x in batch]],cwd=q,env=env,stdout=out,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n');print(key,rc,'verified cells',save(),flush=True)
if save()!=144:sys.exit('some numeric SC175 cells still require repair')
(t/'sc175-light-all-done').write_text('144\n')
