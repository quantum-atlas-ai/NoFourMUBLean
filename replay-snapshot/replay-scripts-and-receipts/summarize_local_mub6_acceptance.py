from continue_proofs_dec03 import w,t,done
from pathlib import Path
import json,fcntl,subprocess
base=Path('pursuits/mub6');hand=base/'HANDOVER.md';record=lambda key:json.loads((w/base/'notes'/(key+'.json')).read_bytes())
with (t/'local-delivery.lock').open('a') as guard:
 fcntl.flock(guard,fcntl.LOCK_EX)
 for key in ['fourier-source-tube-Group00','four-original-sc175-at-published-radii','sc175-continuous-cohort-Windows33','sc175-released-408-graph','first-physical-on-local-branch']:assert done(key)
 h=(w/hand).read_text();mark='## 本轮已经复验的进展'
 assert h.count(mark)==1 and '## 12 月 4 日凌晨的本地验收点' not in h
 rows={};sc0=record('sc175-cell00-03')
 for part in [record('sc175-short-physical-cells')['cells'],record('sc175-segmented-physical-cells')['cells'],{'Cell00_03':sc0},record('sc175-windows33')['cells']]:
  for n,row in part.items():
   if n in rows:assert rows[n]==row['words']
   rows[n]=row['words']
 first=record('seed0-arithmetic-replay')['original_coordinates_in_either_build'];fairs=record('fourier-normal-fits')
 assert len(fairs['lean_numeric']['Group00']['axioms'])==4 and record('sc175-released-graph')['label_count']==408
 msg=f'''## 12 月 4 日凌晨的本地验收点

截至北京时间 03:37，完整基的最大元定理仍需种子图册、边界转移和 Tao 排除证书，尚未达到最终验收。

| 对象 | Lean 已通过 | 本轮尚待核验 |
|---|---|---|
| 四个 Fourier 种子 | 2346、2569、2598、2634 的仿射包络进入 Fourier 半径 7/40。对这四行的直接法向拟合，两个 π 端点、四个方向及 1/50 误差预算已通过内核。[原数据与内核回执](notes/fourier-normal-fits.json) | 对每颗整球排除四组基，再实例化 97 球。 |
| SC175 | 收录的整数检查覆盖 {len(rows)}/144 个相位窗口，共 {sum(rows.values()):,} 个原提示词。33 个窗口得到连续覆盖，其中 4 个已消去算子和半径前提。408 标签的原图通过了六团排除。[连续覆盖](notes/sc175-geometric-window-replay.json) · [原半径四窗口](notes/sc175-four-continuous-slabs.json) · [原图](notes/sc175-released-graph.json) | 剩余相位窗口和物理边上的内积排除。 |
| 首球 | 原物理图的 741 行、274,170 对均已接入标签排除。两套树检查按原坐标去重共 {first['distinct']}/144 片，其中 {first['native_snapshot']} 片为原几何构建的具名回执。[物理图](notes/seed0-physical-graph.json) · [树分片](notes/seed0-arithmetic-replay.json) | 全部树分片进入同一个整球排除定理。 |
| Tao | M24 末两段原序候选已接到 775,680，封存的完整第 30 批止于 761,856。[末段](notes/tao-original-refinements/m24-final-two-original-ranges.json) · [整批回执](notes/tao-original-refinements/named-local-continuation.json) | 第 31 批的全层物理分类及后续细化。 |

'''
 (w/hand).write_text(h.replace(mark,msg+mark))
 subprocess.run(['git','diff','--check','--',hand],cwd=w,check=True)
 subprocess.run(['git','commit','--only','-qm','mub6: distinguish current source enclosures, continuous windows and the open global target','--',hand],cwd=w,check=True)
