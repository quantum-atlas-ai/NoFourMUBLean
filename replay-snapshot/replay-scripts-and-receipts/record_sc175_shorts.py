from pathlib import Path
import fcntl,json,hashlib,re,subprocess,sys,time
w,t=map(Path,sys.argv[1:3]);up=t.parent/'mub6-intake-20261201/no-four';src=t/'sc175-light-qa';rel=Path('KernelAtlas/X/SC175/Subslabs')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
rd=w/'pursuits/mub6/notes/sc175-short-physical-cells.json'
baselog=t/'sc175-light-cells-Cell01_02.log';txt=baselog.read_text()
assert (t/'sc175-light-cells-Cell01_02.exit').read_text().strip()=='0' and 'Build completed successfully' in txt
receipts=json.loads((t/'sc175-light-cell-receipt.json').read_bytes())
accepted=re.findall(r'^ℹ .+ Built KernelAtlas.X.SC175.Subslabs.(Cell\d+_\d+) ',txt,re.M);assert len(set(accepted))==6
rows={}
for name in sorted(accepted):
 row=receipts[name];a,b=map(int,name[4:].split('_'));source=src/rel/(name+'.lean');obj=src/'.lake/build/lib/lean'/rel/(name+'.olean')
 assert row['object_sha256']==sha(obj) and row['source_sha256']==sha(source)
 assert source.read_bytes()==(t/'regenerated-six-short-sc'/rel/source.name).read_bytes()
 assert row['axioms']==['propext'] and "'"+row['theorem']+"' depends on axioms: [propext]" in txt
 assert row['words']==int(re.search(rf'^noncomputable def hs_{a}_{b} : List ℕ := unpackL \d+ (\d+)',source.read_text(),re.M)[1])
 rows[name]=row
assert all((t/'regenerated-six-short-sc'/k).read_bytes()==(src/k).read_bytes() for k in [Path('KernelAtlas/SC175Replay/Numerics.lean'),Path('KernelAtlas/SC175Replay/Data.lean')])
record={'upstream_revision':subprocess.check_output(['git','-C',up,'rev-parse','HEAD'],text=True).strip(),'lean_toolchain':(src/'lean-toolchain').read_text().strip(),'build_checkpoint':json.loads(re.search(r'^LOCAL_CHECKPOINT (.+)$',txt,re.M)[1])['identity'],'cells':rows}
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);rd.write_text(json.dumps(record,indent=2)+'\n')
 f=w/'pursuits/mub6/routes/fourier-seed-enclosures.md';s=f.read_text()
 f.write_text(s+'\n另有六个短分片 '+ '、'.join('`'+n+'`' for n in sorted(rows))+' 已按发布的整片 `decide +kernel` 验收。六片都保留原数值及 `subL` 声明，逐片公理为 `propext`。使用上述物理生成器加 `--direct` 与相应的 `--cell A B` 参数，可逐字节重建全部六个具名输入。[物理声明、词数及源文件和对象哈希](../notes/sc175-short-physical-cells.json)\n')
 paths=['pursuits/mub6/experiments/export_sc175_physical_cell.py',str(rd.relative_to(w)),str(f.relative_to(w))]
 subprocess.run(['git','add','--',*paths],cwd=w,check=True)
 subprocess.run(['git','diff','--cached','--check','--',*paths],cwd=w,check=True)
 subprocess.run(['git','commit','--only','-qm','mub6: replay six further released physical SC175 cells and bind their actual kernel decisions','--',*paths],cwd=w,check=True)
print('Verified six new physical cells', sorted(rows),sum(r['words'] for r in rows.values()))
