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

本地普通 1 线程共享池以 Lean 4.35.0 核验了每层最前、中间、最后各 512 个真实候选，即三层合计 4,608 个不同候选。首段三个净核时间分别为 12.966、12.111、10.819 秒；中间分别为 22.509、22.120、15.659 秒；末段分别为 27.350、21.696、16.803 秒。96 等分层后段实际原始 ID 达到 8,146,534,227。外层两批严格监督调用分别耗时 87.89 秒与 178.87 秒，最高峰值 RSS 为 1,687,880 KiB，各区间定理都通过三个标准公理的白名单检查。

按早、中、末样本等权估算，全量源匹配在单个相同处理核心约需 8.81、5.42、2.04 小时，三层合计约 16.27 核时；分片、首次导入、物理归并、持久缓存及远端调度所需时间另计。完整数字证书已经生成，以上是本地抽样的内核范围和对全量成本的估算。

[全量具名计划](kernel-schedule.json)固定 186 个模块的 SHA-256，并将实际候选、模板适配、逐层物理分类和最终消费者编排为 56 个串行作业。M=24、48、96 的有限模块上限分别为 12,288、16,384、20,480 个真实候选。一个作业通常检查两个有限模块，再核少量引用既有数值证明的模板适配器，随后释放 runner，使其他研究可以穿插运行。后续层直接引用已核模板的确切模块名；原始模板的正文和有限源匹配可以分别复现。[全量生成器](../../experiments/tao-clique/refined_kernel_plan.py)

数学消费者 `from_twelve_to_terminal` 已在普通 1 线程共享池、3 GiB 上限下严格重放，退出码为 0，耗时 153.71 秒，峰值 RSS 1,741,140 KiB。给定三层实际物理分类和一个无偏点的真实 M=12 保留盒，它将该点经过闭盒二分和实际父序传至 6,270 个确切末格之一。[真实闭盒细分与连续传递](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinementGeometry.lean)

从 OQ 根目录重新生成并读回所有源证书。任取原序区间均可生成为对应的 Lean 检查文件。示例覆盖最后一级的首 512 条原始候选。

```bash
exp=pursuits/mub6/experiments/tao-clique
data=pursuits/mub6/notes/tao-original-refinements
python3 -B "$exp/refined_transport.py" replay /tmp/tao-refined
python3 -B "$exp/refined_transport.py" check "$data"
python3 -B "$exp/refined_kernel_plan.py" "$data" /tmp/tao-full-sources /tmp/tao-kernel-schedule.json
python3 -B "$exp/refined_transport.py" lookup "$data" 96 511
python3 -B "$exp/export_refined_transport_lean.py" "$data" shard 96 0 512 /tmp/Refined96First512.lean
```
