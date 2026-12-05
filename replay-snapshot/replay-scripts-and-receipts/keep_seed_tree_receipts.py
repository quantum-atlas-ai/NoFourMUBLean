"""Retain the original source layouts and compiler hashes as the local first-seed tree completes."""
import fcntl,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
w,q,t,e=map(Path,sys.argv[1:5]);project=q/'.lake/mub6-joint/work/package';rel=Path('MUB6Joint/Seed0Native')
receipt=Path('pursuits/mub6/notes/seed0-native-local-continuation.json')
check=t/'trace-only-qa';check.mkdir(exist_ok=True)
for n in ['lakefile.toml','lean-toolchain','lake-manifest.json','VerifyTrace.lean']:shutil.copy2(t/'packed-qa'/n,check/n)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
while True:
 doc=json.loads((w/receipt).read_bytes());existing={x['module'] for x in doc['slabs']}
 new=[];hashes=[];root=project/'.lake/build/lib/lean'/rel
 for obj in sorted(root.glob('Slab*.olean')):
    name=obj.stem;module='MUB6Joint.Seed0Native.'+name;decl=module+'.checked'
    if module in existing:continue
    src=project/rel/obj.with_suffix('.lean').name;tr=obj.with_suffix('.trace')
    if not tr.is_file():continue
    d=json.loads(tr.read_bytes())
    if d['synthetic']:continue
    msg=' '.join(a['message'] for a in d['log']);ax=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",msg,re.S)
    if not ax:continue
    axioms=[s.strip() for s in ax[1].split(',')];assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    inputs=[h for tag,h in d['inputs'] if tag.endswith('/'+str(rel/src.name)) and isinstance(h,str)];assert len(inputs)==1
    assert len(d['outputs']['o'])==1;binary=d['outputs']['o'][0].split('.')[0]
    methods=[key for key,folder in [('default-1536','seed0-reviewed'),('split-after-257','seed0-short')] if src.read_bytes()==(t/folder/src.name).read_bytes()]
    tracked=w/'pursuits/mub6/formalization/joint'/rel/src.name
    if tracked.is_file() and tracked.read_bytes()==src.read_bytes():methods.append('tracked')
    if not methods:continue
    stream=t/'seed0-short'/('native-'+name[4:].replace('_','-')+'.json')
    assert stream.read_bytes()==(t/'seed0-reviewed'/stream.name).read_bytes()
    hashes.extend([f'source\t{inputs[0]}\t{src}',f'object\t{binary}\t{obj}'])
    new.append({'module':module,'theorem':decl,'source_sha256':sha(src),'olean_sha256':sha(obj),'lake_input':inputs[0],'lake_output':binary,'axioms':axioms,'layouts':methods,'words':len(json.loads(stream.read_bytes())),'stream_sha256':sha(stream)})
 total=len(existing)+len(new)
 if not new or (len(new)<4 and total<144 and time.time()-(w/receipt).stat().st_mtime<3600):
    if len(existing)==144:break
    time.sleep(60);continue
 tag=f'first-tree-digests-{total:03}';f=t/(tag+'.tsv');f.write_text('\n'.join(hashes)+'\n')
 with (t/(tag+'.log')).open('w') as out:
    rc=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','--no-build','lean','VerifyTrace.lean'],cwd=check,env=dict(env,MUB6_RECEIPT_HASHES=str(f)),stdout=out,stderr=subprocess.STDOUT)
 (t/(tag+'.exit')).write_text(str(rc)+'\n')
 if rc:sys.exit('An independent source/object hash requires investigation')
 assert f'Verified {len(hashes)} recorded' in (t/(tag+'.log')).read_text()
 with (t/'local-delivery.lock').open('a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX);assert json.loads((w/receipt).read_bytes())==doc
    doc['slabs']=sorted(doc['slabs']+new,key=lambda r:r['module']);(w/receipt).write_text(json.dumps(doc,indent=2,ensure_ascii=False)+'\n')
    hand=Path('pursuits/mub6/HANDOVER.md');s=(w/hand).read_text();s,n=re.subn(r'首球整树已有 \d+ 个不同的具名分片通过源码、编译对象及公理闭包复核。Lake 独立回读了这 \d+ 组输入输出摘要。',f'首球整树已有 {total} 个不同的具名分片通过源码、编译对象及公理闭包复核。Lake 独立回读了这 {total} 组输入输出摘要。',s);assert n==1;(w/hand).write_text(s)
    paths=[str(receipt),str(hand)]
    subprocess.run(['git','-C',str(w),'add','--',*paths],check=True);subprocess.run(['git','-C',str(w),'diff','--cached','--check','--',*paths],check=True)
    subprocess.run(['git','-C',str(w),'commit','--only','-qm',f'mub6: bind {total} first-seed kernel slabs to the original streams and compiled objects','--',*paths],check=True)
 print('Verified',total,'of 144 actual first-seed slabs',flush=True)
