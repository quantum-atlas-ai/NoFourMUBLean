"""Record only source-reconstructed, kernel-checked segmented SC175 subL decisions."""
from pathlib import Path
import fcntl,hashlib,json,os,re,subprocess,sys,time
from continue_proofs_dec03 import t,w,e,env
up=t.parent/'mub6-intake-20261201/no-four';q=t/'sc175-light-qa';tool=t/'trace-only-qa';rel=Path('KernelAtlas/X/SC175');out=t/'sc175-segmented-receipt-sources';out.mkdir(exist_ok=True)
sys.path[:0]=[str(w/'pursuits/mub6/experiments'),str(up/'kernel_atlas/generators')]
from export_sc175_physical_cell import physical_source,physical_parts,hint_boundaries,write_parts,released_words,source_text
from kpack import split_text
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=Path('pursuits/mub6');file=base/'notes/sc175-segmented-physical-cells.json';route=base/'routes/fourier-seed-enclosures.md';objects=q/'.lake/build/lib/lean'/rel/'Subslabs'
while True:
 old=json.loads((w/file).read_bytes()) if (w/file).is_file() else {'upstream':'827b48379bf52fc0272654afe54f682f7eb77036','lean_toolchain':(w/'lean-toolchain').read_text().strip(),'cells':{}}
 pending={}
 for obj in sorted(objects.glob('Cell*.olean')):
  cell=obj.stem;a,b=map(int,cell[4:].split('_'))
  if cell in old['cells']:continue
  src=q/rel/'Subslabs'/(cell+'.lean')
  if f'import KernelAtlas.X.SC175.PhysicalParts.{cell}.' not in src.read_text():continue
  trace=obj.with_suffix('.trace')
  if not trace.exists():continue
  tr=json.loads(trace.read_bytes());decl=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}'
  if tr['synthetic'] or not any("'"+decl+"' depends on axioms: [propext]" in v['message'] for v in tr['log']):continue
  pending[cell]=(a,b,obj,src,tr,decl)
 if not pending or len(pending)<(4 if not old['cells'] else 5) and not (t/'sc175-light-all-done').exists():
  if not pending and (t/'sc175-light-all-done').exists():break
  time.sleep(30);continue
 inputs=[];new={}
 for cell,(a,b,obj,src,tr,decl) in pending.items():
  pub=source_text(up,f'X/SC175/H2Slab{a:02}');orig,width,packed,digits=released_words(pub,a,b,split_text)
  record=json.loads((t/'sc175-partitions'/(cell+'.json')).read_bytes())
  assert record['words']==digits and len(record['cuts'])==1729
  cuts=record['cuts'];children={tuple(map(int,k.split(','))):v for k,v in record['children'].items()}
  write_parts(out,a,b,orig,width,packed,digits,hint_boundaries(cuts,children,257),split_text)
  explicit=src.read_text().startswith('import Lean.Elab.Command\n')
  physical_parts(out,a,b,digits,physical_source(a,b,digits,cuts,children,pub),explicit_command_import=explicit)
  fs=[*sorted((out/'HintParts'/cell).glob('*.lean')),*sorted((out/'PhysicalParts'/cell).glob('*.lean')),out/'HintData'/(cell+'.lean'),out/'Subslabs'/(cell+'.lean')]
  summaries={}
  for f in fs:
   r=f.relative_to(out);dst=q/rel/r;assert f.read_bytes()==dst.read_bytes(),r;summaries[str(r)]=sha(f)
  key=next(v for k,v in tr['inputs'] if k.endswith(str(rel/'Subslabs'/src.name)))
  oh=tr['outputs']['o'][0].split('.')[0];inputs += [f'source\t{key}\t{src}',f'object\t{oh}\t{obj}']
  digest=hashlib.sha256(json.dumps(summaries,sort_keys=True,separators=(',',':')).encode()).hexdigest()
  new[cell]={'theorem':decl,'words':len(digits),'physical_parts':len(list((out/'PhysicalParts'/cell).glob('*.lean'))),'explicit_command_import':explicit,'source_files':len(fs),'closure_sha256':digest,'source_sha256':sha(src),'olean_sha256':sha(obj),'lake_input':key,'lake_output':oh,'axioms':['propext']}
 total=len(old['cells'])+len(new);key=f'sc175-segmented-source-digests-{total:03}'
 manifest=t/(key+'.tsv');manifest.write_text('\n'.join(inputs)+'\n');log=t/(key+'.log')
 with log.open('w') as fd:
  rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','--no-build','lean','VerifyTrace.lean'],cwd=tool,env=dict(env,MUB6_RECEIPT_HASHES=str(manifest)),stdout=fd,stderr=subprocess.STDOUT)
 assert rc==0 and f'Verified {len(inputs)} recorded' in log.read_text()
 with (t/'local-delivery.lock').open('a') as lk:
  fcntl.flock(lk,fcntl.LOCK_EX);old['cells'].update(new);old['cells']=dict(sorted(old['cells'].items()))
  (w/file).write_text(json.dumps(old,indent=2)+'\n')
  s=(w/route).read_text();head='分段归约的具名回执现有 ';para=f'{head}{total} 片。每片核验原发布 `subL` 物理谓词，传递公理均为 `propext`。表中记录的源码集合按路径排序，将路径与文件 SHA-256 组成紧凑 JSON 对象后计算 SHA-256。Lake 另行重算根模块的源码与对象指纹。[逐片词数、生成选项和编译摘要](../notes/sc175-segmented-physical-cells.json)'
  if head in s:s=re.sub(re.escape(head)+r'[^\n]*',lambda m:para,s)
  else:s=s.rstrip()+'\n\n'+para+'\n'
  (w/route).write_text(s)
  ps=list(map(str,(file,route)))
  for cmd in [['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm',f'mub6: verify {total} dense SC175 physical decisions on the original packed streams','--',*ps]]:subprocess.run(['git',*cmd],cwd=w,check=True)
 print(total,'audited segmented physical slabs',flush=True)
