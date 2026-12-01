# Tao 筛 24、48、96 等分层的原始候选和模板见证

候选编号使用发布者实际遍历的顺序。设 $s$ 是上一层存活数组的下标，$t$ 为五个二进制子位组成的整数，第一个坐标为最高位，则本层候选下标为 $32s+t$。其第 $i$ 个源坐标为父坐标的两倍加该子位。表中另存了原始五位坐标的高位在前 $M$ 进制整数。96 等分原格编号可超过 32 位，候选行摘要按无符号 64 位小端整数依次计算。

| 等分数 | 真实父项 | 原序候选 | 删除 | 保留 | 实际使用的模板 |
|---:|---:|---:|---:|---:|---:|
| 24 | 24,240 | 775,680 | 758,940 | 16,740 | 9,611 |
| 48 | 16,740 | 535,680 | 527,520 | 8,160 | 11,860 |
| 96 | 8,160 | 261,120 | 254,850 | 6,270 | 5,631 |

从 [M=12 实际保留数组](../tao-m12-original-transport.md)出发，按既有整数筛的六列顺序产生三层真实候选；以第一列能证明排除的列为见证。每条删除记录保存公开模板下标、六列之一、坐标排列、共轭标志。逐坐标由欧几里得除法提取整数绕数，要求余数为零。保留记录保存该层发布数组中的原下标。三个二进制文件合计约 3.9 MiB。[生成与完整查询程序](../../experiments/tao-clique/refined_transport.py)

独立读回每个二进制记录时，按父序和五个子位重新解码源坐标，无需重新排序或选择列。对全部 1,572,480 个候选检查其原始格编号互不重复，对 1,541,310 次删除重算五个整数方程，对各层的每个保留下标检查恰好出现一次。上一层的保留数组按发布顺序成为下一层的父数组。三个新层的父序与保留数组均命中公开 JSON 摘要，最后一层的 6,270 个五位坐标命中 `d90f162b86f38d7668bfb0ac3c1f0bde51254a5b9da7473ec71829840f4a8dbf`。清单还包括每一层的原候选次序、原始二进制及压缩件摘要、分列与绕数计数。[原始记录清单](refined-transport.json)

Lean 的真实输入表直接复用前一级的保留函数。`initial_link` 对齐 12→24；`parent_links` 对齐 24→48 与 48→96。[输入表](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinedTables.lean) · [原始整数匹配检查器](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinedTransport.lean)

从 OQ 根目录重新生成并读回所有源证书。任取原序区间均可生成为对应的 Lean 检查文件。示例覆盖最后一级的首 512 条原始候选。

```bash
exp=pursuits/mub6/experiments/tao-clique
data=pursuits/mub6/notes/tao-original-refinements
python3 -B "$exp/refined_transport.py" replay /tmp/tao-refined
python3 -B "$exp/refined_transport.py" check "$data"
python3 -B "$exp/refined_transport.py" lookup "$data" 96 511
python3 -B "$exp/export_refined_transport_lean.py" "$data" shard 96 0 512 /tmp/Refined96First512.lean
```
