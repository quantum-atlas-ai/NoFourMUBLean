"""Add source-reproduced short cells to the native-object receipt only after each successful local Lake batch."""
from pathlib import Path
import fcntl,hashlib,json,os,re,subprocess,sys,time
w,t,up=map(Path,sys.argv[1:4]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_sc175_physical_cell import direct_cell
from project_sc175_arithmetic import source_text
path=Path('pursuits/mub6/notes/sc175-short-physical-cells.json');route=Path('pursuits/mub6/routes/fourier-seed-enclosures.md');root=t/'sc175-light-qa';rel=Path('KernelAtlas/X/SC175/Subslabs')
rep=t/'short-named-all-regenerated';rep.mkdir(exist_ok=True);sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();dense=set(json.loads((t/'sc175-concat-fingerprints.json').read_bytes()))
while True:
 doc=json.loads((w/path).read_bytes());known=set(doc['cells']);parts=json.loads((t/'sc175-light-cell-receipt.json').read_bytes())
 direct={f.stem for f in (root/rel).glob('Cell*.lean') if f.stem not in dense|{'Cell00_01'} and ('PhysicalParts.'+f.stem+'.') not in f.read_text()}
 assert known <= direct
 if known==direct:
  for name in direct:
   a,b=map(int,name[4:].split('_'));direct_cell(rep,a,b,source_text(up,f'X/SC175/H2Slab{a:02}'))
   src=root/rel/(name+'.lean');obj=root/'.lake/build/lib/lean'/rel/(name+'.olean')
   assert src.read_bytes()==(rep/'Subslabs'/src.name).read_bytes() and sha(src)==doc['cells'][name]['source_sha256'] and sha(obj)==doc['cells'][name]['object_sha256']
  print('All',len(direct),'unchanged short roots accounted for; roots with PhysicalParts imports have their separate segmented receipts.',flush=True);break
 candidates={k:v for k,v in parts.items() if k in direct-known}
 if len(candidates)<5 and len(known)+len(candidates)<len(direct):
  if (t/'sc175-light-all-done').exists():break
  time.sleep(25);continue
 checks={};new={}
 for log in t.glob('sc175-light-cells-*.log'):
  flag=log.with_suffix('.exit')
  if not flag.exists() or flag.read_text().strip()!='0':continue
  s=log.read_text();checkpoint=re.search(r'^LOCAL_CHECKPOINT (.+)$',s,re.M)
  if not checkpoint or 'Build completed successfully' not in s:continue
  for name in list(candidates):
   if not re.search(r'(?:Built|Replayed) KernelAtlas\.X\.SC175\.Subslabs\.'+name+r'(?:\s|$)',s,re.M):continue
   a,b=map(int,name[4:].split('_'));row=candidates.pop(name);direct_cell(rep,a,b,source_text(up,f'X/SC175/H2Slab{a:02}'))
   file=root/rel/(name+'.lean');obj=root/'.lake/build/lib/lean'/rel/(name+'.olean');assert file.read_bytes()==(rep/'Subslabs'/file.name).read_bytes()
   assert sha(file)==row['source_sha256'] and sha(obj)==row['object_sha256'] and row['axioms']==['propext']
   assert "'"+row['theorem']+"' depends on axioms: [propext]" in s
   new[name]=row;checks[log.stem]=json.loads(checkpoint[1])['identity']
 if new:
  with (t/'local-delivery.lock').open('a') as lock:
   fcntl.flock(lock,fcntl.LOCK_EX);v=json.loads((w/path).read_bytes());assert v==doc;v['cells'].update(new);v['cells']=dict(sorted(v['cells'].items()));v.setdefault('later_checkpoints',{}).update(checks);(w/path).write_text(json.dumps(v,indent=2)+'\n')
   n=len(v['cells']);s=(w/route).read_text();start=s.index('另有六个短分片') if '另有六个短分片' in s else s.index('原始短分片回执现有 ')
   link='](../notes/sc175-short-physical-cells.json)';end=s.index(link,start)+len(link)
   (w/route).write_text(s[:start]+f'原始短分片回执现有 {n} 片。每个已收录的具名 `sub2` 定理均在固定的 `subL` 物理检查器上使用发布的整片 `decide +kernel` 通过，公理均为 `propext`。使用上述生成器的 `--direct` 和相应的 `--cell A B` 参数可逐字节重建其输入。[逐片声明、词数、检查点和源码及对象哈希](../notes/sc175-short-physical-cells.json)'+s[end:])
   paths=list(map(str,[path,route]));subprocess.run(['git','add','--',*paths],cwd=w,check=True);subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True);subprocess.run(['git','commit','--only','-qm',f'mub6: bind {n} original short SC175 physical cells to their verified Lean replay','--',*paths],cwd=w,check=True)
  print('Verified',n,'source-identical short decisions in the continuation ledger',flush=True)
 if len(set(doc['cells'])|set(new))==len(direct):break
 time.sleep(25)
