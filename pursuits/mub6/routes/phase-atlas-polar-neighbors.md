# 用极点与相邻边核验四维球冠覆盖

源证书用每个球冠的整数法向量 $v_i$、正 dyadic 高度 $h_i$ 和四元指标表描述边界。以下方法直接检查局部数据，避免先证明外部程序正确枚举了凸包的所有面。设 $P=\{y\in\mathbb R^4:v_i\cdot y\le h_i,\ \forall i\}$。目标是对每个单位向量 $x$ 找到 $v_i\cdot x\ge h_i$ 的冠。[上游证书格式，§4a](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/FORMAT.md)

## 有限证书蕴含任意连续方向被覆盖

令非空有限表 $S$ 的成员 $s$ 带四个激活方程 $A_s s=b_s$。对每个 $j=0,1,2,3$，给出同表中的邻点 $t_j$，要求 $t_j$ 保留另外三个等式并严格释放第 $j$ 个，即 $a_j\cdot t_j<b_j$。还要求所有表列点 $s$ 满足 $s\cdot s<1$。

若某个单位向量 $x$ 避开所有闭冠，则对所有 $i$ 有 $v_i\cdot x<h_i$。选取表中使 $x\cdot s$ 最大的 $s$。对四个邻点设 $\delta_j=b_j-a_j\cdot t_j>0$，以 $(s-t_j)/\delta_j$ 为第 $j$ 列组成矩阵 $D$。激活平面与邻点的相交关系给出 $A_sD=I_4$，所以 $DA_s=I_4$。极大性给出 $x^{\mathsf T}D\ge0$（逐项），未命中球冠给出 $A_s(x-s)<0$（逐项），从而
\[
 x\cdot(x-s)=x^{\mathsf T}D A_s(x-s)\le 0 .
\]
于是 $0\le\|x-s\|^2\le s\cdot s-x\cdot x<0$，矛盾。按半径除以任意 $r>0$ 即得原始半径球冠。严格实证 $s\cdot s<1$ 足以完成论证。若改用弱不等式，最后须推出 $x=s$ 并用任一激活等式排除严格未命中。

## 发布数据的核查范围

在原始证书 SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf` 上，从每个四元组的四个整数齐次平面求带符号余子式向量，约为正分母的最简齐次坐标。程序直接对每个激活平面回代，按三元指标生成邻接，对两端分别检查被释放平面的严格松弛。它同时核对重复条目、退化交点、球范数和未配对的三元组。[全量检查程序](../experiments/check_seed_atlas_polar_neighbors.py) · [全部逐记录回执](../notes/phase-atlas-polar-neighbor-check.json.gz)

| 实际输入 | 所有 2,775 个 seed 加 Fourier 边界球 | Fourier 边界球 |
| --- | ---: | ---: |
| 球冠数 | 117,391 | 19,611 |
| 四元组交点数 | 550,347 | 120,258 |
| 恰有两个端点的三元组数 | 1,100,694 | 240,516 |
| 两端分别核验的严格释放关系数 | 2,201,388 | 481,032 |
| 范数恰为 1 的交点数 | 0 | 0 |
| 最简齐次整数的最大位数 | 158 | 97 |

运行 `python3 -B pursuits/mub6/experiments/check_seed_atlas_polar_neighbors.py --jobs 2 --report /tmp/mub6-polar.json`。2026-12-01 实测 2,776 份全数通过，墙时 36.31 秒、用户态 67.28 秒。相比[立方体面的树证书](phase-atlas-cap-coverage.md)，这条路线用 550,347 个交点替代 15,894,778 个叶盒。前述时间只对应精确 Python 算术；每个球的转移、图包络、Stage C 排除和 Tao/Fourier 输入均有独立的核验义务。

## Lean 连续定理与首个完整实例

`hits_of_directed_neighbors` 对有限顶点表证明上述最大化论证。`hits_of_integer_neighbors` 把正分母、平方范数、激活等式与邻边松弛的整数测试，变为对所有实数半径 $r>0$、所有满足 $\sqrt{\sum w_i^2}=r$ 的 $w$ 的球冠覆盖。零基编号 2764 的 6 个冠、8 个顶点和 32 条定向边已用 `by decide +kernel` 逐项求值；`seed2764_polar_covers` 返回原列表的冠编号。原 OQ 锁下实际联编与公理查询通过，公理为 `propext`、`Classical.choice`、`Quot.sound`。该实例联编含基础源码和监督器墙时 64.53 秒，峰值 RSS 1,282,984 KiB。[通用定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPolarCover.lean) · [原始数值实例](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPolarPilot.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasPolarRegression.lean)

`python3 -B pursuits/mub6/experiments/export_seed_atlas_polar.py seed 2764 /tmp/PolarPilot.lean` 从归档的原始 cap 和四元组重新导出该例的完整 Lean 源文件。[实例导出器](../experiments/export_seed_atlas_polar.py)

## 大表分窗与实测

对大图使用 `rowTest`。每个顶点检查其范数、四个激活等式和四个离开平面的严格不等式。对另三个平面的保留，只要按索引在邻点激活表找到同一冠就可使用已经验证的激活等式。由 `PassesWindow.join` 将相邻整数窗口接合，`hits_of_window` 使完成的全范围窗口产生原次序的冠编号。数值表用二分分派定位条目，逐组生成 Lake 模块，规避长线性查表和一次性大约简。[极点分片生成器](../experiments/export_seed_atlas_polar_shards.py)

seed 0 有 34 个冠、158 个极点。按每个内核约简 8 行、每个源码模块 16 个约简生成并核验，含监督器、数学源码和最终全称结果的本地校准耗时 81.78 秒，用户态 77.21 秒，峰值 RSS 1,340,280 KiB；`Generated.Seed0000.sphereCovered` 的公理只有三项标准公理。相同输入直接核四组全表谓词也通过，墙时 155.12 秒、RSS 3,113,164 KiB。

```bash
python3 -B pursuits/mub6/experiments/export_seed_atlas_polar_shards.py \
  QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch --start 0 --stop 1
qatlib-env run --no-prepare -- lake build QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed0000.Result
```

在验证专用工作树中使用上述命令；`--start/--stop` 指定半开区间，`--with-edge` 额外输出 Fourier 边界图。每个 Result 模块都从通过的窗口得到同一实际数据的连续球面命题，并输出公理。全量 550,347 个极点的外部整数验证和已实际编译的有限样例范围仍分别记录。

## 全域检验输入与合成目标

按默认窗口参数从固定证书生成全部 2,776 份可独立验收的 `Result`，共 19,567 个 Lean 模块、185,450,081 字节源文本。Fourier 一球占 2,036 个模块。每条[输入清单](../notes/phase-atlas-polar-lean-inputs.json.gz)固定该球的文件数量、字节数、文件名和内容摘要。完整生成用时 99.59 秒，峰值 RSS 为 526,308 KiB。这是输入生成和身份绑定的范围，实际内核通过数须另查构建及公理回执。

在专用验证工作树内，先对全量运行上一节的生成器（`--start 0 --stop 2775 --with-edge`），然后运行：

```bash
python3 -B pursuits/mub6/experiments/assemble_phase_atlas_polar.py \
  QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch --receipt /tmp/mub6-c2-sources.json.gz --assemble
cmp /tmp/mub6-c2-sources.json.gz pursuits/mub6/notes/phase-atlas-polar-lean-inputs.json.gz
```

[合成工具](../experiments/assemble_phase_atlas_polar.py) 生成 `QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.AllBoundaryCaps`。每个分支都必须给出其原始冠族及从该族所有实际顶点窗口得到的证明。最终声明 `all_boundary_spheres` 对 2,776 个原始记录索引全称量化，其中 `0..2774` 为 seed，`2775` 为 Fourier 边界球。合成源码已经生成，完整定理通过仍以全部依赖及最终模块的实际内核验收为准；此定理的数学范围限于 C2 球面覆盖。

### Gitea 首批逐球内核输出

2026-12-01 的 run 18561 使用固定验证提交 `811a48e02c4c4d30f23d29b05dc7c0d5a01cc1fb`。校准 job 22304 对源编号 0 与 2764 的严格消费者通过。首个正式批次 job 22305 在同一提交上完成 0 至 48 共 49 个球，逐个输出了 `sphereCovered` 和三项标准公理以及目标通过标志。这 49 个与已有七个局部样例按原始编号去重后有 55 个球。回执固定每球的源摘要、Lean 源字节数、模块数、原始定理及公理输出、完整下载日志摘要和对应 job。[校准](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18561/jobs/22304) · [首个完成批次](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18561/jobs/22305) · [49 球逐项回执](../notes/phase-atlas-polar-kernel/18561-22305.json.gz) · [回执与白名单复核](../experiments/record_polar_kernel_job.py)

首个 runner 当时的 `memory.high` 是 40 GiB，校准前实际余量为 410 MiB。仅对任务自己的独立检出中 17,138 个单链接普通包文件做 clean-page advice 后，受监督器重新测得 6,812 MiB，零个文件错误。第 1 分组当时被派至另一空 checkout，余量仅 896 MiB，未能进入内核；后续恢复可复用同一独占加锁的暖检出，并以合成模块读回全部原始依赖。[原始容量日志](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18561/jobs/22306)

恢复 run 18590 在完全相同的球冠输入上校验旧 49 球的 Gitea 成功状态、原目标和逐球摘要，然后在同一独占暖检出从第 1 组续跑。第 1 组 job 22401 已核验编号 49..98 的 50 个球，验证提交为 `0c782b9bbc1fd290ca84494ddeea06fd768d4585`。已完成批次连续覆盖 0..98，连此前六个不同索引的小样例共 105 球。每个后续分组单独积累通过回执。[恢复作业](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18590) · [第二个回执](../notes/phase-atlas-polar-kernel/18590-22401.json.gz)

2026-12-03 回读同一固定验证提交的五份完整作业日志。第 2 批核过种子 99 至 150，第 20 至 23 批核过种子 1021 至 1209。每条记录都含具名 `sphereCovered`、三条标准公理的输出、相同输入清单中的源文件摘要和成功标记。新增 241 个球面后，远端逐球证据覆盖 848 个球面，结合七个本地实例去重得 854 个。第 24 批在依赖下载时中断，此次未计入。此处的覆盖是球面方向被球冠覆盖；落入邻球内部的转移仍需各自的证明。[逐球核验记录](../notes/phase-atlas-polar-kernel/) · [区间清单](../notes/phase-atlas-polar-resume.json)
