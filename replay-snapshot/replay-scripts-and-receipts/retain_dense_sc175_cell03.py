"""Bind the accepted dense decision to the published literal, every staged source and the recorded compiled module."""
from pathlib import Path
import fcntl,hashlib,itertools,json,re,subprocess,sys,time
from continue_proofs_dec03 import t,w
up=t.parent/'mub6-intake-20261201/no-four'
sys.path[:0]=[str(w/'pursuits/mub6/experiments'),str(up/'kernel_atlas/generators')]
from export_sc175_physical_cell import physical_source,physical_parts,hint_boundaries,write_parts,released_words,source_text,HELPER
from kpack import split_text
root=t/'regenerated-bound-physical03';root.mkdir(exist_ok=True)
published=source_text(up,'X/SC175/H2Slab00');decl,width,packed,words=released_words(published,0,3,split_text)
rec=json.loads((t/'sc175-partitions/Cell00_03.json').read_bytes())
assert rec['words']==words and len(words)==12432 and len(rec['cuts'])==1729
children={tuple(map(int,k.split(','))):v for k,v in rec['children'].items()};cuts=rec['cuts']
write_parts(root,0,3,decl,width,packed,words,hint_boundaries(cuts,children,257),split_text)
physical_parts(root,0,3,words,physical_source(0,3,words,cuts,children,published),explicit_command_import=True)
for file in [HELPER,HELPER.with_name('ReplaySteps.lean')]: (root/file.name).write_bytes(file.read_bytes())
local=t/'sc175-light-qa';rel=Path('KernelAtlas/X/SC175')
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
allfiles=sorted(f.relative_to(root) for f in root.rglob('*.lean'));assert len(allfiles)==40
for f in allfiles: assert (local/rel/f).read_bytes()==(root/f).read_bytes(),f
while not (t/'sc175-thin-cell03.exit').is_file():time.sleep(12)
assert (t/'sc175-thin-cell03.exit').read_text().strip()=='0'
log=(t/'sc175-thin-cell03.log').read_text()
ck=json.loads(re.search(r'^LOCAL_CHECKPOINT (.+)$',log,re.M)[1])
assert ck['local_only'] and 'Build completed successfully' in log
path=Path('Subslabs/Cell00_03.lean');obj=local/'.lake/build/lib/lean'/rel/path.with_suffix('.olean')
src=local/rel/path;trace=json.loads(obj.with_suffix('.trace').read_bytes());theorem='NoFourMUBs.KernelAtlas.X.SC175.sub2_0_3'
quote="'"+theorem+"' depends on axioms: [propext]"
assert not trace['synthetic'] and quote in log and any(quote in i['message'] for i in trace['log'])
all_sources={str(rel/f):h(root/f) for f in allfiles}
record={'upstream':'827b48379bf52fc0272654afe54f682f7eb77036','lean_toolchain':(w/'lean-toolchain').read_text().strip(),'theorem':theorem,'statement':next(x.split(' := by')[0] for x in published.splitlines() if x.startswith('theorem sub2_0_3 ')),'axioms':['propext'],'words':len(words),'bits_per_word':width,'published_declaration_sha256':hashlib.sha256(decl.encode()).hexdigest(),'physical_parts':len(list((root/'PhysicalParts/Cell00_03').glob('*.lean'))),'source_sha256':h(src),'olean_sha256':h(obj),'lake_input':next(v for k,v in trace['inputs'] if k.endswith(str(rel/path))),'lake_output':trace['outputs']['o'][0],'checkpoint':ck['identity'],'source_files':all_sources}
assert record['physical_parts']==12
base=Path('pursuits/mub6');ledger=base/'notes/sc175-cell00-03.json';route=base/'routes/fourier-seed-enclosures.md';hand=base/'HANDOVER.md'
with (t/'local-delivery.lock').open('a') as fd:
 fcntl.flock(fd,fcntl.LOCK_EX)
 if (w/ledger).exists():
  assert json.loads((w/ledger).read_bytes())==record
  sys.exit(0)
 (w/ledger).write_text(json.dumps(record,indent=2)+'\n')
 s=(w/route).read_text()
 old='物理分片另须在原 `subL` 上核验 `sub2_0_3`。';assert s.count(old)==1
 (w/route).write_text(s.replace(old,'物理分片也已通过。12 份子树证明按原遍历顺序合成 `sub2_0_3`，核验的是原始打包声明上的 `subL = true`，公理仅为 `propext`。把下文物理生成命令的参数换成 `--cell 0 3 --explicit-command-import` 可重建该目标。[40 份源码摘要及内核回执](../notes/sc175-cell00-03.json)'))
 s=(w/hand).read_text()
 old='该片的物理谓词和四个 Fourier 球的排除仍待核验。';assert s.count(old)==1
 (w/hand).write_text(s.replace(old,'同一分片的物理谓词 `sub2_0_3` 已在 Lean 4.35 的整数检查器通过，12 份子树证明合成原始整片检查，公理为 `propext`。四个 Fourier 球的局部排除还需要完整 SC175 半径定理。[密集分片回执](notes/sc175-cell00-03.json)'))
 ps=[str(ledger),str(route),str(hand),str(base/"experiments/export_sc175_physical_cell.py")]
 for command in [['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: certify the original 12432-word SC175 cell 00 03 against the physical predicate','--',*ps]]:subprocess.run(['git',*command],cwd=w,check=True)
print(theorem,record['olean_sha256'],flush=True)
