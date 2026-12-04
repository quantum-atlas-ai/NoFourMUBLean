# 第 0 个种子 Stage C 图的两组六团排除

发布者的 Stage C 验证器在第 0 个种子构造了 741 个标签、33,988 条正交候选边 $O$ 和 109,716 条无偏候选边 $U$。保留邻接掩码的输入是[第 0 个种子的几何记录](seed0-stagec-geometry.json.gz)，压缩文件 SHA-256 为 `32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072`。按原标签顺序将每一行写成 93 字节无符号小端整数，$O$、$U$ 两张表的 SHA-256 分别为 `537468b2b88078856728c7bccbc854f3a2225e8a40df001a6b397884591b9fd1`、`7c7691ad5acd62df12854e8614cfee804540260e85c67731497182f1270667fd`。作者原验证器报告 363,856 个搜索步骤。[发布者的有限图命题](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/StageC/Assembly.lean#L25-L29)

对每个顶点 $a$，$U(a)$ 在图 $O$ 中能用五个独立集覆盖。若第二组的六个标签全部与 $a$ 有 $U$ 边，任选包含各标签的独立集，其中两个标签必被分配给同一集，所以它们之间不存在 $O$ 边。对第一组取任一顶点即可得到发布者所需的 `NoTwoCliques`。这个论证还排除了单个顶点的整个 $U$ 邻域内出现一个 $O$ 六团；独立集之间允许重叠。[Lean 中对任意有限图的引理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCGraphColorCover.lean)

[证书提取程序](../experiments/export_stagec_seed0_graph.py)先按照顶点顺序贪心填充独立集。718 个邻域立即得到五色以内的覆盖。其余 23 个采用 DSATUR，先选已被相邻顶点占用颜色最多的顶点，再按剩余度数及标签序号打破平局。所有邻域均获覆盖。程序将原来 2,383 个不同的局部颜色按全图 $O$ 兼容性合并，得到 384 个独立集模板。它逐项检查每个模板内部无 $O$ 边，并检查每个 $U$ 行确实被指定的五个模板覆盖，再输出原始 $O/U$ 邻接数、模板成员掩码及每个顶点的五个模板编号。[Lean 中的原始邻接表与模板](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCSeed0GraphData.lean)

[第 0 个种子的 Lean 证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCSeed0Graph.lean)对 384 个模板各自扫描全部 741 行，检查在模板中的顶点其 $O$ 行与模板按位交集为零。每份证书处理连续八个模板。之后核全部 741 个顶点的 $U$ 行与分配给它的五个模板的并集，用区间拼接引理产生全图结论。对六维原始指标 `Fin 3 ⊕ Fin 3` 的[严格回归](../../../verification/QatlibOpenQuestionsTests/MUB6StageCSeed0GraphRegression.lean)保留原定义中的两个单射、两个正交六团与 36 个跨边条件。

2026-12-01，Lean 4.35.0 内核通过全部 48 份八模板证书、所有 741 个覆盖及全图排除定理；`#print axioms no_two_cliques` 返回 `propext`、`Classical.choice`、`Quot.sound`。284,544 次逐行测试中，共有 39,511 项实际模板成员还要验证其完整正交行与该模板不相交。

这项有限图结论只依赖所列 741 个标签的精确邻接表。把它用于此种子下的连续排除，仍须在 Lean 中把实际无偏向量送入这些标签，并证明真实的正交与无偏关系分别映到同一份 $O/U$ 表。全图谱其余种子的有限图也需分别核对。

在 OQ 根目录重新生成并独立检查所有掩码与归属。

```bash
python3 -B pursuits/mub6/experiments/export_stagec_seed0_graph.py \
  pursuits/mub6/notes/seed0-stagec-geometry.json.gz --lean-data /tmp/StageCSeed0GraphData.lean
cmp /tmp/StageCSeed0GraphData.lean QatlibOpenQuestions/OpenQuestions/MUB6/StageCSeed0GraphData.lean
```

[联合消费者](../formalization/joint/MUB6Joint/Seed0Graph.lean)导入作者的 `NoFourMUBs.StageC.Assembly` 与 OQ 图证书，直接把定理赋给 `NoFourMUBs.StageC.NoTwoCliques`。联合工程的两侧都用 4.35 生成依赖文件后，可在[已有联合工程](../formalization/joint/README.md)额外放入该源，并单独核验。

```bash
joint=.lake/mub6-joint/work/package
mkdir -p "$joint/MUB6Joint"
cp pursuits/mub6/formalization/joint/MUB6Joint/Seed0Graph.lean "$joint/MUB6Joint/"
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.Seed0Graph)
```


## 第 0 个种子需要比一阶中心界更强的删边规则

对 Tao 例外有效的一阶办法也在这个种子的 741 个真实标签上检验过。令 $S$ 是两标签中心的未归一化相位内积，$r$ 是两半径之和。正交候选的必要条件是 $|S|≤2π\sqrt6r$，无偏候选的是 $\big||S|-\sqrt6\big|≤2π\sqrt6r$。仅用这两个条件建图，能找到两组各六个标签，组内 30 对与跨组 36 对全部满足各自条件。两组标签的原编号为 `[13,104,217,382,387,627]` 和 `[122,142,330,505,512,719]`。

独立的有理数复核使用经 Lean 核验的 576 项相位表及每项 $2·10^{-8}$ 误差，逐项比较原始 dyadic 半径。全部组内余量大于 0.219812，全部跨组余量大于 0.001328。论文的实际最终图删掉了其中 9 条正交候选边和 13 条无偏候选边。由此可知，若要保留第 0 个种子的双六团排除，至少须对这个反例中的一条边使用更强的连续判据。它给出了检验后续删边证明的 22 个具体源编号对。[可重放的 66 对检查](../experiments/check_seed0_first_order_pair.py) · [源图与精确半径](seed0-stagec-geometry.json.gz)


## 二阶中心检验已经足以排除第 0 个种子的双六团

对原 741 个中心及半径，重新计算论文的直接检验与二阶支撑检验，得到 **42,388 条可能正交边与 136,848 条可能互无偏边**。这取的是上游联合检验之前的整张图，两个 NumPy 布尔数组按原顺序、类型及形状所得的 SHA-1 前缀 `0fbf4dad24a0d1af` 与原始运行一致。每个复相位采用 576 项整数表及 $2·10^{-8}$ 的误差。统一为六项中心和 $S$ 计入 $12·10^{-8}$ 的误差。对每项 $\mathrm{Im}(\bar S q_j)$ 增加 $25·10^{-8}$ 后取平方和及外向平方根上界；对 $2π$、半径与 $|S|$ 也朝保留候选的方向取界。[整数建图及摘要复核](../experiments/seed0_support_graph.py)

在当前剩余的标签集合中，若某标签的互无偏邻域能由五个正交独立集覆盖，它就不能属于任意一组兼容六元组。对两组对称使用此规则，每轮剩余的标签数为 **741 → 231 → 118 → 44 → 0**。各轮共复用 1,583 个独立集。另一项直接枚举逐个扩展两组六团，结论相同。该图比原最终图多 8,400 条正交候选边和 27,132 条无偏候选边。第 0 个种子在有限图步骤可以省去联合方向的进一步删边。完整的物理排除仍须把所有二阶删边与连续相位向量连接，并补足前面各层删盒的可靠性。[四轮排除的通用推理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCRankCover.lean) · [具体图与证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportGraph.lean)

```bash
python3 -B pursuits/mub6/experiments/seed0_support_graph.py .lake/Seed0SupportGraphData.lean --checks .lake/Seed0SupportGraphChecks.lean
cmp .lake/Seed0SupportGraphData.lean QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportGraphData.lean
cmp .lake/Seed0SupportGraphChecks.lean QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportGraphChecks.lean
diff -qr .lake/Seed0SupportChecks QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportChecks
qatlib-env run -- lake build QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraph
```


原图中的第一个实际连续删边消费者现已在内核通过。取标签 13 和 330 的原始五维中心以及两者的同一 dyadic 半径 $4458670145098449/144115188075855872$。对这两个球内任意两个含自由全局相位的向量，Lean 证明未归一化内积的模方不能等于 6。与标签编号、中心、半径和原图删边的对应由上面的脚本逐项核对。所用 6 项整数表下标为 `[0,240,258,306,570,360]`，真实中心和的模至多 1.52，投影梯度的二范数至多 1.49，两组位移相减后的弧度二范数至多 0.39。两个通用二阶必要条件、取整界和这个具体物理结论一起以严格公理审计重放通过，158 秒、峰值 RSS 约 1.58 GiB。[欧氏相位球的二阶估计](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCEuclideanSupport.lean) · [复相位取整误差](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCRoundedSupport.lean) · [两球无法互无偏](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportEdge.lean)


复核入口将范围分为 7 个独立集模块和 6 个对称性模块，分别用 1 个 Lean 进程检查，再用 `checked_append` 连接相邻区间。先前把同样 1,583 个模板和全部 741 行放入单个解释器进程，在 4 GiB 限额处退出；该次单进程没有完整内核回执。分块不改变任何真实边和整数输入。

统一的有理证书还包含中心模的下界、上界、梯度上界和弧度位移上界。对全部 274,170 个不同中心对按原序进行完整整数重算后，直接检验删去 226,970 条正交候选边与 114,937 条无偏候选边，二阶检验再删 4,812 条与 22,385 条。所得逐行位掩码仍与原始二阶源图完全相同。在 Lean 中，给定通过有限整数/有理比较的证书，两个必要条件已经接到实际中心的整数绕数、原半径及任意连续标签成员。这一通用可靠性定理与每个实际输入是否已获内核回执分别计数。[四个有限删边判据](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCDiscreteSupport.lean) · [真实标签对的连续消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCLabelPair.lean)

原序最前 20 个实际标签给出 190 个不同中心对。逐对检查输入中的中心、半径和支撑图两种边掩码后，Lean 对任意落在相应球内的连续向量证明了 190 条正交排除、188 条无偏排除。188 条中有 99 条可用直接估计，其余 89 条使用二阶估计。有限表、连续传递与最终定理在 Lean 4.35 共享池中一起重新检查，耗时 232.50 秒，峰值 RSS 1,788,128 KiB，公理为 `propext`、`Classical.choice`、`Quot.sound`。全表共有 274,170 个中心对。[真实标签与成对输入的生成器](../experiments/seed0_edge_witnesses.py) · [连续传递与 190 对核验](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0EdgeTransport.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6Seed0SupportEdgeWindow.lean)

### 从整型源数据验证连续删边

每个标签半径均不超过 $31/1000$。对同一标签球内的任意两个向量，中心相位相同，差向量允许独立的全局相位。用统一的已验中心界和弧度上界 $2/5$，内核排除了全部 741 个标签上的正交与互无偏，包括同一标签内取不同的向量。[同一标签的连续物理定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SameLabel.lean)

对不同标签，六项中心和的实部、虚部、模平方与投影梯度可以在原 $10^8$ 分母上做整数运算。Lean 证明这些整数判据推出原有有理判据，且图上两个方向的删边均有对应的连续结论。前 32 行的 496 个无序对和最后一行的 740 个无序对已全部逐项验证。合计 1,236 个不同输入，包含 1,133 条正交排除与 776 条互无偏排除，各自在两个方向都成立。逐行证明量化一行内的所有原编号。全图共有 274,170 个不同标签对，其余行的状态另按实际运行回执记录。[整数判据推导](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCIntegerSupport.lean) · [前 32 行](../../../verification/QatlibOpenQuestionsTests/MUB6Seed0FirstIntegerRows.lean) · [第 740 行](../../../verification/QatlibOpenQuestionsTests/MUB6Seed0FinalIntegerRow.lean)

当各行均已完成且四轮有限图证书通过时，`no_two_from_seed_labels` 排除两组各六个正交向量全部跨组互无偏。此结论量化实际的连续复向量，输入还要求它们各自落在这 741 个标签中。原始筛除格的覆盖证明是额外的数学义务。[区间组合与真实向量消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PhysicalGraph.lean)

### 连续向量允许直接使用双向无偏边

两列的内积互为共轭，所以模平方等于 6 时两个方向都满足无偏条件。四轮着色消去因此可以使用“两个方向都存在”的无偏边；该关系自身对称。给定五色覆盖、每个颜色掩码的正交独立性及四个删除域，Lean 即可在原连续向量上排除双六团。先前针对单向原表的有限定理仍可由同一证明和原表对称性得到。[双向着色证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportGraphLogic.lean) · [连续向量与共轭内积](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PhysicalGraph.lean)

独立性证书给出每个实际掩码的正位编号。Lean 对照原掩码，逐号检查对应源正交行与掩码按位交为零，最后核实没有剩余的位。经平衡查表的全部 741 个正交行均与原表逐项相等。第一段和最后一段的 111 个不同掩码在本地通过，耗时 219.14 秒，峰值 RSS 1,486,220 KiB。原始邻域覆盖第 0 至 79 和第 720 至 740 行也已通过，耗时 110.15 秒。完整入口组合 25 个独立性区间、10 个邻域区间和四个域。[源码生成器](../experiments/seed0_mask_hints.py) · [全量具体着色](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PhysicalColoring.lean) · [直接消费着色的列向量定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0ColoredObstruction.lean)

覆盖全体掩码的命名验证任务已提交，其四个目标从首段到最终连续消费者依次构建。该任务与 35 批原始标签对作业分开，完成情况按各自实际内核回执计。[着色作业 #18739](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18739) · [固定源码及已完成的局部回执](seed0-physical-coloring-verification.json) · [原始标签对作业](seed0-physical-row-runs.md)

原单向图定理还要求原跨组邻接表本身对称。在旧验证分支，`Symmetry0.verified` 的 144 行最高位逐步检查在 4 GiB 限额内触发内核资源错误。现对同一原图核对每一行与平衡查表完全相同，以原始置位编号检验反向位，最后把 32 行的小段重组回原有具名区间。出现错误的同一前 144 行（包含到第 159 行的五个全段）已经在一般 3 GiB 预算下从源重放，退出 0、245.95 秒，峰值 RSS 1,465,748 KiB，三个标准公理。整张原表有 24 个这样的对称性区间，完整回执另计。物理定理使用的双向无偏关系具有独立的对称性证明。[原始第一个对称区间](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportChecks/Symmetry0.lean) · [位证书到原检查器的可靠性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SymmetryHints.lean)

修复已送往同一物理着色缓存的独占作业，按顺序复核旧失败模块与整张原单向图。77 份源文件独立重生后逐字一致。[修复作业 #18760](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18760) · [已通过的 144 行源检查](seed0-raw-graph-verification.json)

两次具名重建（#18739、#18760）的源码核对完成，缓存预检却沿用了另一个独占目录名，在 Lean 启动前退出。已修正目录检查，将同一批原始文件的着色与单向图目标合入一次新核验，两个旧清单的源码哈希均保留。[修正后的联合核验 #18847](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18847) · [范围与机器回执](seed0-physical-coloring-verification.json)

联合核验 #18847 已成功，六个具名目标包括原单向图的实际布尔对称性、全表双六团排除、原掩码着色和严格消费者。全部输入与作业的确切源码逐一核过哈希。在 741 个源标签上，这两条有限图路线均有具名结果；连续物理应用仍需完整的标签分配与删边依据。[六项返回时间与核验范围](seed0-raw-coloring-named-18847.json)
