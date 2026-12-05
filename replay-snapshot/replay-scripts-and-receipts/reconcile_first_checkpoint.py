import fcntl,json,sys,subprocess
from pathlib import Path
w,t=map(Path,sys.argv[1:3]);driver=t/'integrate_finite.py';s=driver.read_text()
old='''nextrow=f"下一批从第 {rows} 行开始。" if rows<741 else ""
pending[h]=(s[:a]+f"首球物理删边已通过第 {gs['batch']} 号批次，连续覆盖 {rows}/741 行和 {gs['stop']:,} 个无序标签对。"+nextrow+status+s[z:]).encode()'''
new='''final_batch=prefix/"seed0-final-pair-batch.json"
if gs["batch"]==33 and (repo/final_batch).is_file():
    certified=load(repo,final_batch)
    assert certified["first_pair"]==gs["stop"] and certified["past_last_pair"]==274170
    assert certified["verified_numbered_batches"]==35 and "Batch034" in certified["outputs"]
    rows=741
    physical="首球物理删边已通过第 34 号批次，35 批逐段覆盖 741 行、274,170 个无序标签对。本机正在汇总各批，统一定理为 `all_actual_pairs`。"
elif gs["batch"]==34:
    assert rows==741 and any(o["module"].endswith(".AllRows") for o in gs["outputs"])
    physical="首球物理删边已通过第 34 号批次，覆盖 741 行、274,170 个无序标签对。Lean 已在本机核准统一定理 `all_actual_pairs`。"
else:
    physical=f"首球物理删边已通过第 {gs['batch']} 号批次，连续覆盖 {rows}/741 行和 {gs['stop']:,} 个无序标签对。下一批从第 {rows} 行开始。"
pending[h]=(s[:a]+physical+status+s[z:]).encode()'''
assert s.count(old)==1;driver.write_text(s.replace(old,new));compile(driver.read_text(),str(driver),'exec')
h=Path('pursuits/mub6/HANDOVER.md');f=w/h
with (t/'local-delivery.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);s=f.read_text();a=s.index("首球物理删边已通过第");z=s.index("Tao 的 24",a)
 assert "下一批从第 730 行开始" in s[a:z]
 s=s[:a]+'首球物理删边已通过第 34 号批次，35 批逐段覆盖 741 行、274,170 个无序标签对。本机正在汇总各批，统一定理为 `all_actual_pairs`。'+s[z:]
 a=s.index('首球最后一批的 11 个物理行定理');z=s.index('[最后 11 行',a)
 s=s[:a]+'首球最后一批的 `physicalBatch034 : RowRange 730 11` 由第 730 至 740 行的 11 个具名定理合成。'+s[z:];f.write_text(s)
 subprocess.run(['git','diff','--check','--',str(h)],cwd=w,check=True)
 subprocess.run(['git','commit','--only','-qm','mub6: distinguish the completed edge batches from their local aggregate replay','--',str(h)],cwd=w,check=True)
