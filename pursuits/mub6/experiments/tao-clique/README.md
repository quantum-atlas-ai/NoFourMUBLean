# Tao 零维记录的正交图

Brierley–Weigert 用计算代数研究了六维 Hadamard 对的共同无偏向量，排除了 Tao 对的第三组基。Cárdenes Wuttig–Tindall 为同一对矩阵发布了独立的严格区间计算。这里保全后者给出的具体有限图，再核验从图到基数上界的步骤。[原始代数论文](https://doi.org/10.1103/PhysRevA.79.052316) · [上游 Tao 核验器](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/theorems/TC_triple_classification/tao.py)

**具体图的结论。** 2026-12-01 在 python-flint 0.9.0、120 比特精度下重放上游计算。对网格级数 6、12、24、48、96，保留的五维相位盒依次为 7512、24240、16740、8160、6270；逐级 SHA-256 全部吻合上游两份回执。最后得到 155 个有序标签和 70 条候选正交边。对这张图给出一个三着色，任何团至多含三个顶点。因而任何六个两两正交的候选向量，一旦其标签映射把正交关系送到这些边，就会产生矛盾。[具体中心、边和三着色](graph.json) · [Lean 基数定理](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoOrthogonalityGraph.lean) · [独立消费者](../../../../verification/QatlibOpenQuestionsTests/MUB6TaoGraphRegression.lean)

**同一标签内的正交性。** 对每个保留盒按原整数切分重新分配标签，6270 个盒全部归入 155 类。以 $M=96$ 计，每类的居中平方距离分子最大值均在 0 至 48 之间。上游使用的半径是 $s=\sqrt{m/(6M^2)}+\sqrt{29/6}/(2M)$；第一个项来自本标签分子 $m$，第二个项覆盖一个相位盒。Lean 用完整整数表验证每个标签都满足 $s<1/10$，从而可以消费上游 `norm_ip_gt_of_inLabel`：同属这么一个标签的两条扁平向量，其未归一化内积模大于 $\sqrt{6}$。上游 `StageC.bin_bounds` 居中盒定理给出 $29/6$ 估计，实际构造的标签成员关系仍须和坐标绑定。[半径定理](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoLabelRadius.lean) · [同标签连续定理消费者](../../sources/no-four-mubs/OQ/TaoLabel.lean) · [上游居中盒界](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/StageC/Bins.lean)

**连续问题尚需的证明。** 从给定矩阵 $I,T/\sqrt6$ 的所有共同无偏单位向量出发，需要消去全局相位，证明每个真向量都在保留盒或标签的集合内，并证明每一对正交向量必映到列表中的一条边。上游 Arb 检查涉及三角函数的有向区间运算、相位盒排除、聚类半径和图边的梯度不等式。Lean 的 `clique_size_le_three` 直接检查公开图上的着色；`no_basis_of_labels` 保留上面正交关系与标签之间的兼容性假设。本仓 `not_quartetEdge_standardTao_of_labels` 在上游 `QuartetEdge` 的物理模型中使用 155 个实际中心和半径，接收所有候选的标签覆盖与不同标签正交对的边语义，先排除标准 Tao 矩阵。`taoExcluded_of_standard` 再用两个本原三次单位根互为共轭及 Hadamard 等价不变性，连接全域定理所需的整个 Tao 轨道排除。[轨道消费者](../../sources/no-four-mubs/OQ/TaoOrbit.lean)NoFourMUBS 的 `EdgeAtlasCertificate.taoExcluded` 和杨的 `TripleCertificate.taoNoThird` 在其各自的证明中均有证书输入。[NoFourMUBS 证书](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) · [三基分类证书](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/MUBTriples/Assembly.lean)

从 OQ 根复核时，将[MIT 许可的程序及两份原始回执](tao-827b4837.tar.gz) 解包到临时目录；SHA-256 为 `34c5ad3cc68b1bcefd75ab1869670f8b2d7d458d8cfaebe7acb303a1b3cbb7ed`。已安装 python-flint 0.9.0 的 Python 以如下方式重新生成 JSON 与 Lean 输入，并与入库版本逐字节比较。

```sh
tao_dir=$(mktemp -d)
tao_source=pursuits/mub6/experiments/tao-clique
graph_module=QatlibOpenQuestions/OpenQuestions/MUB6/TaoOrthogonalityGraphData.lean
tar -xzf "$tao_source/tao-827b4837.tar.gz" -C "$tao_dir"
python3 -B "$tao_source/replay_graph.py" \
  "$tao_dir/proof/theorems/TC_triple_classification/tao.py" \
  "$tao_dir/graph.json" --lean-data "$tao_dir/GraphData.lean" \
  --check-radii QatlibOpenQuestions/OpenQuestions/MUB6/TaoLabelRadius.lean
cmp "$tao_source/graph.json" "$tao_dir/graph.json"
cmp "$graph_module" "$tao_dir/GraphData.lean"
qatlib-env run -- lake build QatlibOpenQuestionsTests.MUB6TaoGraphRegression
```


## 第一层所有连续盒的 Lean 核验

对每个粗格的五个中心相位，逐列减去 Tao 矩阵相位，再将角度取模。Lean 证明该取模保留复指数，统一界住中点到整盒的误差，并用整数余量判定 264 个互不相同的具体盒。定理 `retained_cover` 证明 $[0,2π]^5$ 中每个同时对六列无偏的点都属于剩余 7,512 盒之一。用原始字典序重建的保留序列 SHA-256 为 `9a2ff973a961d102884a3e6af43bdfd564a3fd0b28579b8044c0bf7136c0d5cb`。后四层仍须分别建立同样的连续保证。[一层证明和公理审计](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoCoarseLevel.lean)

```bash
python3 -B pursuits/mub6/experiments/tao-clique/coarse_witnesses.py .lake/TaoCoarseWitnesses.lean
cmp .lake/TaoCoarseWitnesses.lean QatlibOpenQuestions/OpenQuestions/MUB6/TaoCoarseWitnesses.lean
qatlib-env run --no-prepare -- lake build QatlibOpenQuestions.OpenQuestions.MUB6.TaoCoarseLevel
```


五级共用的第二种删盒检验也已有独立的实数可靠性定理。设 $m_j$ 是一列的五个单位中点相位，$s=1+\sum_jm_j$，每个真实相位偏移满足 $|h_j|\leq t$。定理把真实模方的变化界为 $2t\sum_j|\operatorname{Im}(\overline s m_j)|+t^2(25+5|s|)$，与原作者程序的第二个判据逐项相同。任一盒只要严格超过该界，即能排除其整盒上的无偏等式。后四层每个实际删盒满足相应判据仍需数值证书接入。[二阶判据及公理检查](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoQuadraticSieve.lean)

## 五级整数重放

[整数筛选程序](integer_sieve.py) 从同一 64 项有理多项式生成 576 个相位值。维持标度 $10^8$ 的整数实部、虚部、模方和梯度，逐列使用一阶幅值检验或二阶投影检验。对真实相位的每格误差 $2\cdot10^{-8}$、该误差计入两种检验后的连续可靠性，均有独立 Lean 定理。高精度的查表误差由一个严格检查的旋转步和 576 个有理递推不等式约束。数值平方根仅用来提出一个整数上界，随后逐个核验其平方。[全查表误差](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoIntegerPhase.lean) · [取整后判据的实数证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRoundedSieve.lean)

| 细分数 | 待测格 | 一阶排除 | 二阶排除 | 保留 |
| --- | ---: | ---: | ---: | ---: |
| 6 | 7,776 | 264 | 0 | 7,512 |
| 12 | 240,384 | 169,144 | 47,000 | 24,240 |
| 24 | 775,680 | 571,575 | 187,365 | 16,740 |
| 48 | 535,680 | 375,814 | 151,706 | 8,160 |
| 96 | 261,120 | 156,606 | 98,244 | 6,270 |

五份保留序列的 SHA-256 均与固定原程序一致。表中五级计数来自完整外部整数重放；第一层的全域覆盖另外有内核证明，后四层的全部离散判定尚待逐项接入。以下命令同时检查重生的有理数值表与入库源码一致。

```bash
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/tao-clique/integer_sieve.py --lean-table .lake/TaoIntegerPhaseData.lean
cmp .lake/TaoIntegerPhaseData.lean QatlibOpenQuestions/OpenQuestions/MUB6/TaoIntegerPhaseData.lean
```


在实际半宽 $π/M$ 上，内核另外检查了每个后续层的一个二阶拒绝格。四个五维输入箱都由原始格号绑定到指数表，对任意连续输入角证明 Tao 第一列的未归一化重叠模方不可能为 6。这 4 个见证与前述外部全遍历分开记录。[实际拒绝格与严格公理核验](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoQuadraticCases.lean)


## 6,270 个实际末格与标签的连续半径

五级筛选的最终列表有 6,270 个互异格。按原程序“取剩余首格作中心”的顺序重新构造了 155 个标签。对每一个被分配的格及其指定标签，Lean 都给出了逐坐标的整数绕数、共同相位和总和为零的中心位移，并证明该位移的二范数加上整个末格的半径 $\sqrt{29/6}/192$ 小于等于原程序的对应标签半径。这补上了上方“同一标签内的正交性”所用的实际中心与成员数据。还需证明未标记的连续点均在先前层被合法排除。[通用位移定理](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalGeometry.lean) · [全部实际标签的 Lean 检验](../../formalization/TaoTerminalData.lean.gz)

固定末格列表的 SHA-256 是 `d90f162b86f38d7668bfb0ac3c1f0bde51254a5b9da7473ec71829840f4a8dbf`，生成的 Lean 源码为 `afdf757dd719386e7c65768f8b675689813599f251581c16734fa1963c83388e`。一次按依赖顺序合并源码的核验用时 117 秒，峰值 RSS 约 1.46 GiB。核验覆盖 `Published.assigned` 及其传递公理白名单。下面的末级输入同时经过原公布摘要和整数筛的复核。

```bash
mkdir -p .lake/mub6-tao
python3 -B pursuits/mub6/experiments/tao-clique/integer_sieve.py --terminal-bins .lake/mub6-tao/bins.json
python3 -B pursuits/mub6/experiments/tao-clique/terminal_geometry.py .lake/mub6-tao/bins.json .lake/mub6-tao/Data.lean
gzip -cd pursuits/mub6/formalization/TaoTerminalData.lean.gz | cmp - .lake/mub6-tao/Data.lean
python3 -B pursuits/mub6/formalization/assemble_kernel_check.py .lake/mub6-tao/Check.lean .lake/mub6-tao/Data.lean
qatlib-env run --no-prepare -- lake --no-build lean .lake/mub6-tao/Check.lean
```


## 只用一阶误差界排除 155 个实际标签中的任意六个正交向量

对 155 个原标签的任意两个实际连续向量，若二者正交，内核证明其两个中心的整数相位和满足 $100(S_x^2+S_y^2)\le169\cdot10^{16}$。此处两分量的标度为 $10^8$，每个标签保留原半径，以及各向量独立的全局相位和连续位移。全部 $155^2=24,025$ 个有序标签对逐个与该整数式核对，得到 2,607 条无向边。每个标签的开邻域都能分成至多四个独立集。因此，**任何六个来自这些实际连续标签球的向量都不能两两正交**。这个推论只需一阶估计，原来 70 边图的二阶删边可靠性已从这条证明路线中移除。剩下的全称问题是把 Tao 矩阵的每个无偏向量送入这些已核的标签球。[连续中心误差界](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoLinearEdgePhysical.lean) · [完全由整数定义的候选图](../../notes/tao-wide-integer-graph.md) · [无六个正交向量](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoLabelledBasis.lean)


已将这 6,270 个末格的几何半径直接接到连续向量。对每个指定格和标签，`Published.real_member` 用精确绕数、自由全局相位和原论文的居中盒界给出 `InPublishedLabel`；155 个标签的五个中心坐标也逐个与整数图的独立编码对照。用上方 `terminal_geometry.py` 加 `--physical` 重生该消费者，再用同一依赖合并和监督器命令核验。[连续标签成员证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalMembership.lean)

## 用置换与共轭减少连续删盒证明

对每个实际被删的五维盒，先减去使它被排除的那一列的五个 Tao 指数。各层细分数都是 3 的倍数，相移落在同层网格上。将五个坐标排序，再在该序列与其共轭序列中取固定代表。Lean 的 `original_of_matches` 证明，给定对应的五项整数绕数等式，一份模板证明对原始闭盒上的全部连续角都成立。这个过程保留全局相位、取模绕数和两种误差判据。[对称性](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoSymmetricBoxes.lean) · [原盒与模板的整数量词桥](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoBoxProfiles.lean)

| 每个坐标的细分数 | 原筛排除的实际盒数 | 排序并取共轭后的模板数 | 已核验全部连续输入的不同模板数 |
| --- | ---: | ---: | ---: |
| 6 | 264 | 5 | 5 |
| 12 | 216,144 | 747 | 747 |
| 24 | 758,940 | 9,611 | 9,611 |
| 48 | 527,520 | 11,860 | 0 |
| 96 | 254,850 | 5,631 | 0 |

独立程序验证每个被删盒都产生一个代表，再对全部 27,854 个代表逐一做有理数判据复核。至此 6 与 12 两层的 **752 个模板**已由 Lean 对物理角度逐项核验，用时 272 秒、峰值 RSS 约 2.46 GiB。独立远端已核完全部五层，逐层的不同数值模板数为 5、747、9,611、11,860、5,631，合计 27,854。正式 Lake 模块与严格消费者均通过。[各层声明和固定作业回执](../../notes/tao-template-kernel-18649.json)12 层现已逐一验收全部 248,832 个原编号，包括 216,144 项到模板的映射、24,240 个保留格和 8,448 个无需细化的父格后代。[完整具名核验记录](../../notes/tao-m12-named-kernels-18656.json)先前在后四级核验的四个具体例子仍按原格号单列。模板按固定原序保留，解压 JSON 的 SHA-256 为 `002dc661db3b196b0060f6ff634caf41e6d83f04b98827184c49add120a6ca1a`。[已完成的命名层和公理回执](../../notes/tao-template-kernel-18649.json) · [五级模板数据](../../notes/tao-rejection-profiles.json.gz) · [完整重生程序](compact_sieve.py)

```bash
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/tao-clique/compact_sieve.py replay .lake/mub6-tao/profiles.json.gz
cmp .lake/mub6-tao/profiles.json.gz pursuits/mub6/notes/tao-rejection-profiles.json.gz
python3 -B pursuits/mub6/experiments/tao-clique/compact_sieve.py lean .lake/mub6-tao/profiles.json.gz 12 0 747 .lake/mub6-tao/Profiles12.lean
python3 -B pursuits/mub6/formalization/assemble_kernel_check.py .lake/mub6-tao/CheckProfiles.lean .lake/mub6-tao/Profiles12.lean
qatlib-env run --no-prepare -- lake --no-build lean .lake/mub6-tao/CheckProfiles.lean
```

### 原始保留顺序到真实连续标签的核验

论文按五位 96 进制从高位编码保留格，155 个聚类则以 192 为底从低位编码奇数中点。对每个 `j : Fin 6270`，`Published.source_member` 在原始 `level96.keptCode j` 中读取五位，验证一个实际聚类的位置，取出其成员并逐位比较。6,270 个真实原码均通过。此局部重放使用同一源文件的完整 `level24/48/96` 定义、全部保留表、155 个原始聚类及其成员与严格区间证明，耗时 365.70 秒，峰值 RSS 1,455,452 KiB。单独的连续证明沿用原版 `StageC/Bins.lean` 的五维立方体不等式，吸收五个偏移与固定零坐标的平均相位，在相应坐标盒中得到平方半径上界 $(29/6)/192^2$。实际向量传递及严格公理审计通过，耗时 173.53 秒，峰值 RSS 1,664,624 KiB。[原码到聚类的全体证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalSourceLookup.lean) · [闭盒内任意向量的证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalBox.lean) · [分项回执与实际命名作业](../../notes/tao-terminal-original-lookup.json)

远端命名运行于 2026-12-01 16:58:16 UTC 成功。对同一科学提交的 37 份源码逐一核对哈希后，Lean 依次接受 `TaoTerminalPublished`、`TaoTerminalSourceLookup` 和严格消费者 `MUB6TaoCanonicalSieveRegression`。每个原始末格到实际聚类成员的五个奇数中点坐标均成立；任一满足相应闭盒和坐标关系的向量确实属于一个发布标签。将六个逐分量模长为一、均对 Tao 原矩阵各列无偏的向量接到基排除时，具名定理明确以 12、24、48、96 四层完整物理分类为前提。日志记录了同一个本地检查点内先后 1、5、22 个模块；本次原运行的 Gitea 可下载附件数为零。后三层原始候选的独立串行任务 #18695 已于 16:58:16 UTC 启动，首批已校验完整源清单。[命名核验 #18694](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18694) · [37 份源摘要及具名目标回执](../../notes/tao-terminal-original-lookup.json) · [后三层运行 #18695](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18695)

随后，独立的只读作业 #18785 从两份原始监督器检查点取回了 #18694 的 3 个具名对象及 #18656 的 10 个原格对象。已完整下载 Gitea 附件 2，校验 2,662,956 字节压缩包的 SHA-256 为 `1a2abf29d49993ebbe1df284d63b7c8ee0bbeae987cf9da4f620115cb1096f6b`。13 个实际 `.olean` 共 7,406,880 字节，逐项比对源码 SHA-256、产物 SHA-256 与 Lake 依赖哈希；其中原格的 10 件还与 #18759 独立读到的对象逐字节摘要相同。[可下载的原始 Lean 对象](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18785/artifacts/2) · [全部对象字节数与摘要](../../notes/tao-original-kernel-artifacts-18785.json)

使用下列命令可从上文生成、已核验哈希的末格文件重新生成两份 Lean 源码。科学入口 `no_unbiased_basis_of_classifications` 对 M=12、24、48、96 四个原序筛选分类保留明确前提。[四级条件与连续排除](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoCanonicalSieve.lean)

```bash
mkdir -p .lake/mub6-tao/lookup
python3 -B pursuits/mub6/experiments/tao-clique/terminal_addresses.py .lake/mub6-tao/bins.json .lake/mub6-tao/lookup
cmp .lake/mub6-tao/lookup/TaoTerminalSourceLookup.lean QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalSourceLookup.lean
cmp .lake/mub6-tao/lookup/TaoTerminalPublished.lean QatlibOpenQuestions/OpenQuestions/MUB6/TaoTerminalPublished.lean
```
