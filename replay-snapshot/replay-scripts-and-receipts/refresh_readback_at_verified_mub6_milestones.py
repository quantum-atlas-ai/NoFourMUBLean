from continue_proofs_dec03 import t,w,done
from pathlib import Path
import re,subprocess,datetime,fcntl,json
base=Path('pursuits/mub6');hand=base/'HANDOVER.md';n=base/'notes'
def doc(name):return json.loads((w/n/(name+'.json')).read_bytes())
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 fit=doc('fourier-normal-fits');cons=fit['compiled_consumers'];strings={}
 for table in [doc('sc175-short-physical-cells')['cells'],doc('sc175-segmented-physical-cells')['cells'],{'Cell00_03':doc('sc175-cell00-03')},doc('sc175-windows33')['cells']]:
  for k,v in table.items():assert strings.setdefault(k,v['words'])==v['words']
 one={x['module'].split('.')[-1]:x for x in doc('seed0-native-local-continuation')['slabs']};two=doc('seed0-arithmetic-replay')['kernel_checked_examples']
 for k in one.keys()&two.keys():assert one[k]['stream_sha256']==two[k]['original_stream_sha256']
 four='四个原种子的整个仿射域已由 '+chr(96)+'Group00.original_tubes'+chr(96)+' 证明法向拟合误差不超过 1/50 弧度。'
 if 'MUB6Joint.Mixed.FourPlacedWindows' in cons:four+='每个输入相位矩阵已有同一等价代表，并已在四个原始 SC175 窗口完成实相位分类。'
 elif 'MUB6Joint.Mixed.FourPlaced' in cons:four+='每个输入相位矩阵都已有满足四项 SC175 原半径的等价代表。'
 elif 'MUB6Joint.Mixed.SourceTube' in cons:four+='实际相位矩阵已有等价的水平扰动，同一扰动满足 7/40 的总界和离真实 Fourier 切空间 1/50 的距离界。'
 else:four+='真实 SC175 中的 '+chr(96)+'DirectTube.at_tangent'+chr(96)+' 已将总范数和切平面距离界换为四项发布半径。'
 bound=33 if 'at_original_bars' in doc('sc175-geometric-window-replay') else 4
 tinfo=doc('tao-original-refinements/named-local-continuation')
 assert any(x['batch']==31 and x['stop']==775680 for x in tinfo['batches'])
 level='M24 的全部 775,680 个原序候选和 9,611 个物理模板已接入 '+chr(96)+'All24.physical'+chr(96)+'。'
 high=max((j['stop'] for j in tinfo['batches'] if j['level']==48),default=0)
 if high:level+=f'M48 已归档原序候选 [0,{high:,})。'
 text=f'''## 12 月 4 日凌晨的本地验收点

截至北京时间 {datetime.datetime.now().strftime('%H:%M')}，完整基的最大元定理仍有证书前提。四个原种子的整球四基排除及最终无前提上界尚待验收。

| 对象 | Lean 已通过 | 尚待核验 |
|---|---|---|
| 四个 Fourier 种子 | {four}[四个原始标号和受测定理](notes/fourier-normal-fits.json) | 对四颗整球排除四组基，再扩展到 97 球。 |
| SC175 | 已归档的整数检查覆盖 {len(strings)}/144 个相位窗口，共 {sum(strings.values()):,} 个原提示词。33 个窗口已获连续覆盖，其中 {bound} 个已消去半径和算子前提。原始 408 标签图上的六团排除已通过。[连续覆盖](notes/sc175-geometric-window-replay.json) · [四个原半径窗口](notes/sc175-four-continuous-slabs.json) · [原图](notes/sc175-released-graph.json) | 剩余相位窗口和物理边上的内积排除。 |
| 首球 | 原图的 741 行、274,170 对均已接入标签排除。两套树构建的具名回执去重共 {len(one.keys()|two.keys())}/144 片，分别有 {len(one)} 片和 {len(two)} 片，其中 {len(one.keys()&two.keys())} 片相同。[原物理图](notes/seed0-physical-graph.json) · [原几何构建](notes/seed0-native-local-continuation.json) · [独立整数构建](notes/seed0-arithmetic-replay.json) | 全部树分片进入同一个整球排除定理。 |
| Tao | {level}[整层独立公理审计](notes/tao-original-refinements/m24-complete-physical.json) · [原序分片](notes/tao-original-refinements/named-local-continuation.json) | 继续 M48、M96 和终止层。 |
'''
 docfile=w/hand;old=docfile.read_text();a=old.index('## 12 月 4 日凌晨的本地验收点');z=old.index('\n',old.index('| Tao |',a))+1;docfile.write_text(old[:a]+text+old[z:])
 subprocess.run(['git','diff','--check','--',hand],cwd=w,check=True)
 subprocess.run(['git','commit','--only','-qm','mub6: refresh the four-source, first-ball and complete Tao M24 kernel checkpoint','--',hand],cwd=w,check=True)
