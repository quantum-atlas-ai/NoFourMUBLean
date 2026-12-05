"""Split the 408 physical pair checks of the first released SC175 row while retaining every original multiplier."""
from pathlib import Path
import json,sys,shutil,os,subprocess,time
t,e=map(Path,sys.argv[1:3]);inp=t/'sc175-pair-hints';d=t/'sc175-pair-row0';d.mkdir(exist_ok=True)
ns='NoFourMUBs.KernelAtlas.X.SC175.PairReplay';fqn='KernelAtlas.X.SC175.PairReplay'
headers=['set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+ns,'open NoFourMUBs.KernelAtlas','']
def lean(name,imports,body):
 (d/(name+'.lean')).write_text('\n'.join([*('import '+r for r in imports),'',*headers,*body,'end '+ns,'']))
def lookup(items):
 if not items:return '0'
 if len(items)==1:
  j,h=items[0];return f'(if j = {j} then 0x{h:x} else 0)'
 m=len(items)//2;return f'(if j < {items[m][0]} then {lookup(items[:m])} else {lookup(items[m:])})'
rows=[]
for n in 'OU':
 records=json.loads((inp/('H'+n+'r.json')).read_bytes());items=records[0]
 rows+=['/-- All nonzero '+n+' multipliers of row zero in the published packed table. -/',f'def hint{n}0 (j : Nat) : Nat :=',f'  {lookup(items)}','']
rows+=['/-- Direct and joint physical edge checks of the original first row in published label order. -/',
       'noncomputable def pair0 (j : Nat) : Bool :=',
       '  ((oR2 0).testBit j || edgeOB tab pq (labs2.getD 0 labD) (labs2.getD j labD) ||',
       '    jointOB tab cfg pq t2cfg tq2 (labs2.getD 0 labD) (labs2.getD j labD) (hintO0 j)) &&',
       '  ((uR2 0).testBit j || edgeUB tab pq (labs2.getD 0 labD) (labs2.getD j labD) ||',
       '    jointUB tab cfg pq t2cfg tq2 (labs2.getD 0 labD) (labs2.getD j labD) (hintU0 j))','']
lean('Row000Data',['KernelAtlas.X.SC175.Rows2','KernelAtlas.Joint2K'],rows)
windows=[(i,min(16,408-i)) for i in range(0,408,16)];checks=[];mods=[]
for i,(pos,length) in enumerate(windows):
 tag=f'Row000Part{i:02}';mod=fqn+'.'+tag;mods.append(mod);v=f'checked0from{pos}';checks.append(v)
 lean(tag,[fqn+'.Row000Data'],[f'theorem {v} : allNat {length} (fun k => pair0 ({pos} + k)) = true := by decide +kernel',''])
body=['/-- All 408 orthogonal and unbiased tests of the first real label. -/','theorem physical_row0 : allNat 408 pair0 = true := by',
      '  apply allNat_of_ranges ['+', '.join(f'({i}, {n})' for i,n in windows)+'] (by decide +kernel)','  intro p hp',
      '  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp','  rcases hp with '+ ' | '.join('rfl' for _ in windows),
      '  exacts ['+', '.join(checks)+']','', '#print axioms physical_row0','run_cmd do','  for ax in ← Lean.collectAxioms '+chr(96)*2+'physical_row0 do',
      '    unless #['+', '.join(chr(96)*2+n for n in ['propext','Classical.choice','Quot.sound'])+'].contains ax do','      throwError "unexpected axiom {ax}"','']
lean('Row000',[fqn+'.SparseRows',*mods,'Lean.Util.CollectAxioms'],body);shutil.copy2(inp/'SparseRows.lean',d/'SparseRows.lean')
while not (t/'sc175-double-joint-pair.exit').exists():time.sleep(12)
if (t/'sc175-double-joint-pair.exit').read_text().strip()!='0':sys.exit('individual published joint tests require repair')
p=t/'sc175-factored-release';dest=p/'kernel_atlas/lean/KernelAtlas/X/SC175/PairReplay'
for f in d.glob('*.lean'):
 out=dest/f.name;dest.mkdir(exist_ok=True,parents=True)
 if out.exists():assert f.read_bytes()==out.read_bytes()
 else:shutil.copy2(f,out)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'sc175-physical-edge-row0.log').open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',fqn+'.Row000'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'sc175-physical-edge-row0.exit').write_text(str(rc)+'\n');sys.exit(rc)
