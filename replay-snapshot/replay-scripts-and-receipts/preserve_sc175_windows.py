"""Archive only the source imports of the proved SC175 window theorem, bound to their native Lake traces."""
from pathlib import Path
import fcntl, gzip, hashlib, io, json, re, subprocess, sys, tarfile
from continue_proofs_dec03 import t,w,e,env,done
assert done('sc175-closed-cohort-Windows33')
p=t/'sc175-light-qa';q=t/'sc175-window-cohort';up=t.parent/'mub6-intake-20261201/no-four'
sys.path[:0]=[str(w/'pursuits/mub6/experiments'),str(up/'kernel_atlas/generators')]
from project_sc175_arithmetic import RELEASE,source_text
from export_sc175_hint_parts import released_words
from kpack import split_text
def sha(b):return hashlib.sha256(b).hexdigest()
def packed(j):return json.dumps(j,sort_keys=True,separators=(',',':')).encode()
target='KernelAtlas.SC175Replay.Windows33';compiled={}
todo=[target];inputs={};hashes=[]
while todo:
    m=todo.pop()
    if m in compiled:continue
    path=Path(*m.split('.'));rel=path.with_suffix('.lean');src=p/rel
    obj=p/'.lake/build/lib/lean'/path.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not tr['synthetic'] and any('Lean 4.35.0, commit eb6caf' in k for k,v in tr['inputs']),m
    native=next(v for k,v in tr['inputs'] if k==str(src.resolve()))
    data=src.read_bytes();inputs[rel.as_posix()]=data
    compiled[m]=sha(obj.read_bytes())
    hashes.extend([f'source\t{native}\t{src}',f'object\t{tr["outputs"]["o"][0].split(".")[0]}\t{obj}'])
    todo+=re.findall(r'^(?:public )?import (KernelAtlas\.[\w.]+)',data.decode(),re.M)
assert len(compiled)==187
for name in ('lean-toolchain','lakefile.toml','lake-manifest.json'):
    inputs[name]=(p/name).read_bytes()
assert not json.loads(inputs['lake-manifest.json'])['packages']
records=json.loads((q/'bound-objects.json').read_bytes())
receipt=json.loads((t/'sc175-light-cell-receipt.json').read_bytes())
cells={}
for cell,obj in records.items():
    a,b=map(int,cell[4:].split('_'));full='KernelAtlas.X.SC175.Subslabs.'+cell
    declaration,_,_,words=released_words(source_text(up,f'X/SC175/H2Slab{a:02}'),a,b,split_text)
    row=receipt[cell]
    assert row['words']==len(words) and words==json.loads((t/'sc175-partitions'/(cell+'.json')).read_bytes())['words']
    assert obj==compiled[full]==row['object_sha256'] and row['axioms']==['propext']
    cells[cell]={'roots':[a,b],'words':len(words),'packed_declaration_sha256':sha(declaration.encode()),
                 'hint_words_sha256':sha(packed(words)),'source_sha256':row['source_sha256'],'imported_olean_sha256':obj}
assert len(cells)==33 and sum(x['words'] for x in cells.values())==56678
digests={n:sha(b) for n,b in sorted(inputs.items())}
inputs['MANIFEST.json']=(json.dumps({'upstream':RELEASE,'target':target,'files':digests},indent=2)+'\n').encode()
archive=q/'sc175-windows33.tar.gz'
with archive.open('wb') as out,gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0,compresslevel=6) as gz,tarfile.open(fileobj=gz,mode='w|',format=tarfile.USTAR_FORMAT) as tar:
    for name,data in sorted(inputs.items()):
        info=tarfile.TarInfo(name);info.size=len(data);info.mtime=0;info.mode=0o644
        tar.addfile(info,io.BytesIO(data))
with tarfile.open(archive,'r:gz') as f:
    assert set(f.getnames())==set(inputs)
    assert all(f.extractfile(n).read()==b for n,b in inputs.items())
v=q/'lake-hashes.tsv';v.write_text('\n'.join(hashes)+'\n')
print(len(cells),'root pairs;',len(compiled),'native Lean modules;',archive.stat().st_size,'bytes in the standalone source archive',flush=True)
log=t/'sc175-window-source-closure.log'
with log.open('w') as out:
    ret=subprocess.run([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1',
        '--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600',
        '--stage-timeout','604800','--','lake','--no-build','lean','VerifyTrace.lean'],cwd=t/'trace-only-qa',
        env=dict(env,MUB6_RECEIPT_HASHES=str(v)),stdout=out,stderr=subprocess.STDOUT)
ret.check_returncode()
assert f'Verified {len(hashes)} recorded' in log.read_text()
ty='NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33.checked'
archive_rel=Path('pursuits/mub6/formalization/sc175-windows33.tar.gz')
rec=Path('pursuits/mub6/notes/sc175-windows33.json')
h=Path('pursuits/mub6/HANDOVER.md')
row={'upstream':RELEASE,'lean_toolchain':(p/'lean-toolchain').read_text().strip(),'module':target,'theorem':ty,'axioms':['propext'],
    'phase_slabs':33,'original_hint_words':56678,'source_modules':len(compiled),'kernel_source_and_object_hashes':len(hashes),
    'source_manifest_sha256':sha(packed(digests)),'archive':archive_rel.as_posix(),'archive_sha256':sha(archive.read_bytes()),
    'module_olean_sha256':compiled[target],'cells':cells}
with (t/'local-delivery.lock').open('a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    for rel,data in ((archive_rel,archive.read_bytes()),(rec,(json.dumps(row,indent=2)+'\n').encode())):
        if (w/rel).exists():assert (w/rel).read_bytes()==data,rel
        else:(w/rel).write_bytes(data)
    text=(w/h).read_text();marker='## 上一轮交接时的结果'
    para='SC175 的统一定理 `Windows33.checked` 已按发布树的前两个根坐标组合 33 个具名物理分片，合计 56,678 个原始提示词；公理闭包为 `propext`。这 33 项给出相应坐标处的 `subL` 检查。另有单独通过的 `Cell07_07`，两者去重为 34/144 片、60,908 个提示词。四个 Fourier 包络的无条件排除仍需 SC175 全域证书。[33 片与实际导入对象](notes/sc175-windows33.json) · [独立 Lean 源码包](formalization/sc175-windows33.tar.gz)\n\n'
    para=para.replace('；','，')
    if para not in text:
        assert text.count(marker)==1
        (w/h).write_text(text.replace(marker,para+marker))
    ps=list(map(str,[archive_rel,rec,h]))
    for args in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: bind 33 SC175 physical slabs to one kernel proof on their original root coordinates','--',*ps]):
        subprocess.run(['git',*args],cwd=w,check=True)
print('Saved the independently audited, source-only window theorem to the local research branch.',flush=True)
