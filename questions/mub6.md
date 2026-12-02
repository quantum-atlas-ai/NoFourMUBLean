---
slug: mub6
title: "Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space"
title_zh: "六维复空间中四组 MUB 的存在性与完整排除证书"
kind: open
status: pursuing
resolved_externally: "https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036"
primary_topic: mathematics/structures
---

# Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space

中文题名：六维复空间中四组 MUB 的存在性与完整排除证书。

## 提出背景与来源

本卡沿用既有问题，在本仓中的可追溯引入记录为 [2026-10-19 的提交](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/17b63d4e771e7635262a7575c5a8bd6cabaff24b/docs/open-questions/S4-OPEN-MUB6.md)。该记录仅标明卡片进入本仓的版本，不代表原始文献提出该问题的日期。题义、来源与提出动机保留在下文及所引材料中。

## 研究入口

[进入 pursuit 工作区](../pursuits/mub6/README.md)。本卡保留问题的提出背景与身份关联；下文原卡中的路线与阶段叙述按迁移前版本保留，仅作历史背景参考。当前研究路线、关键障碍与成果均由工作区维护。

类型：open-question-card。主系列：量子信息数学与构造工具。对象：量子测量基的存在性与极值。外部已有覆盖任意四基排除的数学证明与严格计算证书，本仓沿原卡及研究工作区继续核验与重构；本仓进度仍为 `pursuing`。外部来源及 Lean 的条件性覆盖见下方最新核对。

## 论文与来源

- [Mutually Unbiased Bases in Composite Dimensions – A Review](https://arxiv.org/abs/2410.23997v2)，Daniel McNulty、Stefan Weigert；固定版本 2410.23997v2（2026-03-26），发表于 [Quantum 10, 2051](https://quantum-journal.org/papers/q-2026-04-01-2051/)（2026-04-01）。用于历史开放状态、已知构造、受限排除与等价表述。
- [Five Open Problems in Quantum Information Theory](https://doi.org/10.1103/PRXQuantum.3.010101)，Paweł Horodecki、Łukasz Rudnicki、Karol Życzkowski，PRX Quantum 3, 010101（2022-03-03）。其问题 2（作者明确提出）即「构造六维至少四组 MUB，或证明 $\mathbb C^6$ 中不存在七组 MUB」；2026-10-29 注入批次核读 §II.B 全文，作为该问题的早期规范表述与历史定位来源并入本卡，不改变当前独立核验终点。文内转述的构造/排除状态以本卡固定来源为准。
- [IQOQI 开放量子问题集](https://physicsproofs.org/database?tag=iqoqi-open-quantum-problems&per-page=100)（physicsproofs.org 镜像）条目 [#13「Mutually unbiased bases」](https://physicsproofs.org/item/13)，2026-10-29 注入批次并入：同题（非素数幂维数的完全 MUB 组存在性；六维为最小非素数幂情形即本卡终点）。镜像状态 Open in cited source（2026-07-20 巡查），并注记 2026-10-05 部分进展（按镜像巡查转引，未核原文；与本卡固定来源的 OpenAI 主张分别核验，不互相背书）。条目详情页未读；其「一般非素数幂维数」措辞严格包含本卡范围，本卡不据此外扩终点。
- [The maximum number of mutually unbiased bases in dimension six](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf)，OpenAI；标题日期 2026-09-24，固定仓库版本 `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`。Theorem 1.1 声称在 Appendix A 的算术/编译条件下排除任意四组 MUB，得到 $N(6)=3$；该版本 §7 采用 2026-10-04 UTC 的完整重跑主张。
- 配套 [Lean 范围说明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/266.md) 与实际 [Main.lean](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/MutuallyUnbiased/Main.lean)。实际入口结论包括 Fourier 结果及 `∀ n, Attainable n → n ≤ 5`，范围说明明确排除完整 $N(6)\le3$ 的计算机辅助论证。

## 证据与范围

以下保留截至 2026-10-11 的历史源审；后续材料与当前判断见下一节，旧版发布材料缺失不再代表全部外部工作的现状。此前源审：综述核读摘要及 §§2.3、4.1、7、10 的相关内容；预印本核读 PDF pp.1–5、49–58（§7、结论及 Appendix A.1–A.2），并核上述范围说明与 Lean 入口、模型及 Bounds 声明。未审完 76 页全部几何估计，未执行原计算或构建上游 Lean 全部依赖。本卡登记不认证预印本正确，也不宣称数学问题目前仍无人解决。新增核读同固定 commit 的 execution、seed 及 Appendix A 指定段的 LaTeX 原件，未把此项说成重新渲染核读 PDF。完整仓库按未截断子树核查后，仍未取得原文所称七个 C++ 程序、runner、提取清单与完整运行档案；所查明确路径返回 404，缺口仅限所查发布位置，不反证原数学主张。详细来源范围见 [研究 PR 的固定源证据](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631#issuecomment-6103956277)。

固定预印本 PDF 为 817,737 bytes，SHA-256 为 `b4cc74c840c902494d589b51c8e9706490f37cf2735e69a0486122131c6b7446`。原文引用 `verification/code/`、运行 archives 与 `verification/REPRODUCE.md`；本次未从固定发布目录取得对应完整材料。应先定位并锁定原文所称代码和运行数据，再判断可复跑范围。数值运行、作者完整证明主张、独立审核与完整形式化是不同证据层次；较弱 Lean 覆盖不推翻原证明，也不证明原数学问题仍开放。

<a id="external-resolution-20261115"></a>
## 2026-11-15：外部完整排除与 Lean 覆盖核对

Mateo Cárdenes Wuttig 与 Joseph Tindall 的 [Using topology to reveal all mutually unbiased bases in dimension six，arXiv:2611.06917v1](https://arxiv.org/html/2611.06917v1)（2026-11-04）给出任意三基的分类并排除任意四基；其 Theorem 3、补充材料 Proposition S.7 及直接排除路线覆盖本卡的原始量词。固定 [NoFourMUBS 提交 `827b48379bf52fc0272654afe54f682f7eb77036`](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036) 同时发布实际 Lean 源码、全域 atlas 证书与 Arb/Julia 检查器。因此本卡登记 `resolved_externally`，沿用 `kind: open` 与原工作区，不另建同题重构卡。该标记核准外部数学结果与原题的对应，不表示本仓已经重放全部计算或完成形式化。

对 PRX 正文问题 2，只需完成“证明七组不存在”这一分支。OpenAI 发布的全局 Lean 上界 $N(6)\le5$ 已蕴含它；Cárdenes Wuttig–Tindall 的计算机辅助排除进一步给出本卡的精确最大值 $N(6)=3$。两项结论各自的 Lean 覆盖见下表。[OpenAI 形式化说明](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/266.md) · [四基排除与三基分类](https://arxiv.org/abs/2611.06917v1)

Manvir Jaswal 的 2026-11-06 预印本 *Triplets of mutually unbiased bases in dimension six* 给出另一条三基分类证明。作者用一个三阶酉对称判别 Zauner 构造，再沿有限覆盖把任意三基送到具有该对称的情形，并由此恢复无四基结论。附录 A 明列计算假设；本卡将该文登记为独立的计算机辅助论文来源。它与 Jaswal 较早直接排除四基的计算报告有不同的主命题和 DOI。[作者原文与摘要](https://manvirjaswal.github.io/papers/mub-triplets/) · [固定论文记录](https://doi.org/10.5281/zenodo.23991330) 程序和数据已定位到作者固定版本 `10.5281/zenodo.23991125`，可核查附录 A.1 所用的计算环境与实例。[独立计算存档及核验范围](../pursuits/mub6/sources/jaswal-triplets.json)

Cárdenes Wuttig–Tindall 的 [Basic.lean](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/Basic.lean) 将 `FourMUBs` 定义为存在 `U : Fin 4 → Mat6`，四个矩阵均酉，任意两基的每个交叉元素模方均为 `1/6`；没有把第二基限制为 Fourier、有限相位或乘积态。全域覆盖采用四相位重构、非 Tao 类连通性、2,775 个 seed 球及 Fourier 邻域，与旧 OpenAI 九相位搜索路线分别核对。

| 已核来源与实际入口 | 结论、假设及与原题的差额 |
| --- | --- |
| [NoFourMUBS `EdgeXFinal.lean`](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXFinal.lean) 的 `EdgeXFinal.no_four_mubs_seed` | 结论为 `¬ FourMUBs`，但显式参数是 `C : EdgeAtlasCertificate`。[证书结构](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) 及[每球条件](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean#L91-L114) 保留包络、Stage C、边界覆盖与转移、Tao 排除及 Fourier 锚点等证明字段；数值实例由 Lean 外的 Arb/Julia 检查。只使用标准公理不等于没有 `C` 假设，不能称为已在 Lean 内闭合的无参全域终点。 |
| [NoFourMUBS `Radius0175.lean`](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/X/Radius0175.lean) 的 `X.no_quartet_near_F6_r0175` | 对任意 Hadamard `H`，在 `dph H ≤ 7/40` 时证明 `¬ QuartetEdge H`；局部证书已进入内核检查。这一邻域结论本身不覆盖任意第二基。 |
| [Arb 原始回执](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/arb_receipt.json)、[Julia 原始结果](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/julia/RESULT.txt) 与 [输入绑定](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/julia/BINDING.txt) | Arb 记录 `complete_run=true`、`failures=0`、`verdict=PASS`；Julia 记录 2,775/2,775 seed 球、1/1 edge 球、Fourier 与 Tao 均通过。两者绑定同一证书 SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。这是已读取的上游运行证据，不是本仓新重跑。 |
| [OIerYangJZ/mub6-triples-lean `MainTheorem.lean`](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/MUBTriples/MainTheorem.lean) 的 `mubTriple_classification` 与 `no_four_mubs` | 前者接收 `TripleCertificate`；后者还接收 `NoQuartetThroughFourierFamily`。覆盖、逐片分类及 Tao 无第三基是[显式证书事实](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/MUBTriples/Assembly.lean#L51-L61)。不能把这份条件性组装误记为证书和 Fourier 族排除也已在该仓无假设闭合。 |
| [OpenAI 最新固定 scope](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/266.md) 与 [Main.lean](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Analysis/MutuallyUnbiased/Main.lean) | 本轮重新核对最新版本；公开入口仍是 Fourier 消失及 `∀ n, Attainable n → n ≤ 5`，没有从旧卡的五基上界更新成任意四基排除。较弱上界与上述后续完整数学结果分开登记。 |
| [Google DeepMind Formal Conjectures 问题 13 的固定 Lean 源码](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/OpenQuantumProblems/13.lean#L545-L559) | `IsMaxMUBCount 6 k` 同时要求可达 $k$ 与任何可达 $m$ 满足 $m≤k$，可对照本卡的最大元模型。该版本用占位定义给出六维答案和目标题述，另单列五基上界并指向 OpenAI 的真实证明。文件 SHA-256 为 `96153c3765c175654b45f4d94eaa7e8de1d110fa10c7fb36be794ca75fbc4551`。 |
| [maximusrufus/mub6-certified-rerun](https://github.com/maximusrufus/mub6-certified-rerun/tree/ad961ac581c92eb3186f8c2fcb10af61223a7173) 与 [`Mub.boxCert_sound`](https://github.com/maximusrufus/mub6-certified-rerun/blob/ad961ac581c92eb3186f8c2fcb10af61223a7173/lean/Mub/BoxBound.lean) | 对旧 OpenAI 归约下的计算作独立实现和重跑，仍沿用论文的正规形归约。Lean 只证明九维 seed 覆盖中的 box 测试可靠性，不是全域四基排除定理。 |
| [itay-hen/mub6-certificate](https://github.com/itay-hen/mub6-certificate/tree/0addc6308763a30e022c5a0b020deb2e76c56be9) | 96 次单位根网格搜索及该网格得到的 1,920 个三基、四类代表的全连续向量不可扩展证书。连续变量覆盖只针对这些固定三基，不推出任意三基或任意四基的排除。 |
| [Cloudhabil 的实际定理](https://github.com/Cloudhabil/mub6-obstruction-lean4/blob/3d7b14f09a2ea4ed06f5f1fc4979a60428a7340f/ToposMUB6Obstruction.lean) 与 [Lean_MUBs 的 `dim6_upper_bound`](https://github.com/gaius-julius-caesar21/Lean_MUBs/blob/61978aa5fca7899918446034901b6d788e9f2956/MUBsUpperBound.lean#L557-L560) | 前者只是自定义容量函数及有理数的计算等式、不含任意复 ONB 的模型桥；后者为 `HasMUBs 6 m → m ≤ 7`。二者均不能作为四基排除的依据。 |

本仓正将论文的实际证书逐项变成 Lean 证明。完整正交基的三基下界、全域证书推出的三基最大元，以及每个已重放实例的覆盖范围均在下文列出。原题的端点是一个没有证书参数的最大元定理。[全域研究记录](../pursuits/mub6/proof-plan.md#kernel-atlas)

后续用发表源码的原始 Lean 4.33.0-rc2 和固定依赖，从空内核核验了全域排除与两个最大元消费者。显式三基构造给出下界；四基排除和两种最大数表述仍依赖证书语义。完整源码和回执见[工作区归档](../pursuits/mub6/sources/no-four-mubs/README.md)。

## 原始命题

在 $\mathbb C^6$ 中，令 $B_r=(b_{r,1},\ldots,b_{r,6})$ 为正交归一基。是否存在四组基，使

$$
\forall\,0\le r<s<4,\quad\forall\,1\le i,j\le6,\qquad
|\langle b_{r,i},b_{s,j}\rangle|^2=\frac16\,?
$$

正面结论须给满足全部六对约束的精确构造；否定结论须排除任意四组复基。已有三组构造，因此完整否定结论连同该构造给出最大数 $N(6)=3$。

经共同酉变换可取 $B_0=I_6$，其余基对应酉矩阵 $U,V,W$，所有元素以及 $U^\dagger V$、$U^\dagger W$、$V^\dagger W$ 的元素模方均为 $1/6$。第二基对应任意复 Hadamard 矩阵，不能将其限制为 Fourier 族或已知参数族。默认复空间；实空间、近似无偏和有限相位集合是不同问题。

## 当前研究终点

当前入口是对上述固定外部结果的独立核验与重构，按启动时选定的范围冻结合同：核算术与全局排除链，最后在本仓证明任意四组不存在，并以已有三组构造闭合最大数结论。原 OpenAI 路线与后续四相位 atlas 路线按实际采用的来源分别记账；外部已覆盖原题，不自动完成本仓合同，也不将本仓重构称为首次解决。

进一步形式化可研究如何把仍在 Lean 外检查的全域 atlas 数值实例接入可靠的 Lean 验证器，明确可信基、生成/检查资源及到原始命题的完整桥。新的外部结果已经包括严格区间检查器和 Fourier 邻域的内核证书，不能再将这整个方向笼统记作未有先例的新线索；新增内容与新颖性须逐项对照后报告。

## 模型、假设与验收边界

- 全局覆盖须容纳所有连续复相位、等价变换及退化分支；有限搜索网格必须有到整个可行域的覆盖证明，未决区域不能丢弃。
- 原文 Appendix A 的 binary64 舍入、平方根、编译器重排/融合和次正规数条件按原件逐项核对。探针通过与完整算术语义证明分开；无这些机器条件的完整形式化目标须用可靠算术或精确证书闭合相应桥。
- 最终消费者是原始四基命题及最大数结论，可独立验收，无需附加量子算法加速。若声称证书有效或检查成本可控，分别给出检查器可靠性、实际证书验收及声明的生成/检查成本。
- 浮点残差小、局部搜索失败、固定族不可能或较弱五基上界只提供线索/部分结果。原证明某一步有缺口也不推出四组存在；构造反例须精确满足全部原始约束。

## 子问题与技术路线

| 路线 | 首个可核目标 | 完整结论仍需什么 |
| --- | --- | --- |
| 原件与排除链核验 | 定位固定代码/运行数据，核重跑配置、未决分支和原文终止条件 | 全局覆盖、保守误差、实际证书和到任意四基的蕴含；材料未取得时保留缺口 |
| 精确证书与 Lean 检查器 | 给一类排除单元的有理/区间证书和可靠检查定理 | 证书生成覆盖整个域、所有单元通过及最终原始量词桥；局部检查器本身不足 |
| 结构性解析切口 | 严格证明共同酉/相位/置换归约或一个受限 Hadamard 族的障碍 | 扩展到任意复 Hadamard；受限族结论与父目标分别验收 |

初步能力测试可选择一个归约或排除单元检查定理，在启动前固定测试合同并按其范围验收。任意四基排除尚未闭合时，原研究保持 working/Draft；测试问题要独立交研究成功或评级，先按 [研究范围](../pursuits/README.md#research-scope) 确认题义并同步规划，保留全部原问题残余。

## 当前成果与证明缺口

2026-12-01 的重构已收录 NoFourMUBS 的原始 Lean、生成代码与依赖锁，并保存外部三基分类及九维种子盒判据。OQ 的 Lean 定理将原始矩阵模型的任意四基排除与最大元恰为 3 双向等价；全部 2,775 个 seed 的相位坐标框架已在内核中核验可逆。具体球面和转移的核验数量、Tao 记录、固定原始数据及余下的连续条件在研究工作区维护。[源码及版本索引](../pursuits/mub6/sources/README.md) · [完整最大数所需的证明](../pursuits/mub6/proof-plan.md#kernel-atlas)

2026-12-02，原版 Lean 的官方 `leanchecker --fresh` 从空环境重放 `NoFourMUBs.OQ.RecordFreeMaximum` 及完整导入图，退出码为 0。该图包括确切三基下界，以及在给出原几何证书或展开后各项几何见证时最大元为 3 的两种完整正交基表述。复验耗时 1 小时 9 分 3 秒，限额为 1 核、8 GiB，OOM-kill 为 0。所有种子、覆盖转移、Fourier 与 Tao 见证仍须在 Lean 内逐项构造，才能由该端点得到无证书参数的最大值。[原版官方空内核的最终回执](../pursuits/mub6/sources/no-four-mubs/native-recordfree-fresh-retry-verification.json)

2026-12-01 在原版 Lean 4.33.0-rc2 下重新构建了 `EdgeXFinal.no_four_mubs_seed` 与任意四个酉矩阵的严格消费者，两者的传递公理均只有三项标准公理。官方 `leanchecker --fresh` 从空环境重放整个导入图的逻辑声明，退出码为 0。该定理需要一个 `EdgeAtlasCertificate`。[固定原锁的空内核重放回执](../pursuits/mub6/sources/no-four-mubs/native-global-verification.json)

本仓已核验全部 2,775 个种子图坐标框架可逆，以及 5 个图的 10 个实际有向中心根。第 0 个图的 21,277 个末级保留盒已接到 741 个标签的真实半径；两张有限候选图的双六团也已由内核排除。全域重构仍需对实际被删格、删边、相位包络以及其余图间转移给出连续证明。[全表框架](../pursuits/mub6/formalization/README.md) · [两组中心方程的严格消费者](../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasExactCentersRegression.lean)

第 0 个种子的真实中心已经通过全部 36 项单位模与完整 Gram 条件。对原论文的直接相位行差，Lean 在真实正规左逆下证明了任意两张实相位表的导数差界，常数为 (28/5)。在每个单位参数方向上，真实预测函数的三阶导数与固定中点、固定坐标架给出的候选相差至多 (143/1000)。1,920 个原始三阶系数及 1,344 个投影系数均已从论文数据逐项重算。将候选的方向作用接入真实预测器、核准整球雅可比和残差后，才可使用首球完整证书；其余图的同类见证仍须构造。[导数差回执](../pursuits/mub6/notes/seed0-direct-row-variation.json) · [三阶扰动回执](../pursuits/mub6/experiments/first-hessian/cubic-gap-verification.json) · [原始整数系数与验证范围](../pursuits/mub6/notes/seed0-cubic-predictor-proposal.json) 同一对真实中心的存在性、局部完整 Hadamard 和两侧定向现已在一个定理中接合；在原参数球上只剩整管雅可比和中心残差两个显式估计。[首图归约的严格重放](../pursuits/mub6/notes/seed0-published-flat-germ.json)

在论文的原锁中，`greatest_complete_three_of_certificate` 已把下界的三组具体基与上界合成，结论直接量化 Mathlib 的六维复正交基。原 JSON 将 Tao 例外与空 `records` 表分开；与这一实际布局相符的 `greatest_complete_three_of_recordFreeAtlas` 也已通过内核，两条声明均只使用三项标准公理。后者仍要求各个图的语义证书、实际边界转移、Fourier 锚点以及 Tao 排除。全体 2,775 个种子原椭球的相位包络是其中尚未完成的一项。对于首个原椭球，已有内核定理从明确的连续完成块与导数估计，在同一支相位图上推出闭球每一点的 Hadamard 条件、四个种子相位和严格误差。与发布程序一致的直接行差已在 `published_enclosure_anchored` 的整个雅可比、残差与中心条件中对齐。原先以首列为参考的变体在同文件单列。实际输入的核验范围逐项记在研究记录中。[首球整域定理及其假设](../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceEnclosure.lean) · [原锁完整基最大元](../pursuits/mub6/sources/no-four-mubs/OQ/OrthonormalMaximum.lean) · [按实际记录布局的最大元](../pursuits/mub6/sources/no-four-mubs/OQ/RecordFreeMaximum.lean)

同次研究还在 Lean 4.35 中证明，Tao 的全部 155 个原始连续标签球中任意六个向量不能两两正交，两个中心的 24,025 个有序比较逐一通过核验。全部 6,270 个末级保留盒已经对应到这些实际标签；完整 Tao 排除还要把任意无偏向量送入末级保留表。原论文 atlas 的边界球覆盖、图间转移与各图上的连续排除分别记录数量。完整基模型的最大元等价和上述 Tao 连续定理均有正式模块的独立编译回执。[完整基核验](../pursuits/mub6/notes/complete-basis-named-modules-18637.json) · [Tao 核验](../pursuits/mub6/notes/tao-physical-named-18646.json)

长期研究包为 [mub6](../pursuits/mub6/README.md)；唯一详细当前数学快照为 [proof-plan](../pursuits/mub6/proof-plan.md)，逐 G 合同及实际模块/Tests 入口由该研究包导航。

已经有精确三基构造、固定2012 T0对任意扩展向量的排除、显式局部半径 `1/423795496418784`、两个非空132维柱形排除区、48连续角度域的几何障碍以及条件性可靠覆盖检查器。这些不是任意四基不存在性。

原题已通过 `QuantumAlgorithm.MUB.fourBasesExist_iff_linear132` **无损等价**于保留全部Gram/单位模/交叉重叠方程的132实坐标可行性；环境坐标减少不表示已证明可行域为空。[完整模型桥](../QatlibOpenQuestions/OpenQuestions/MUB6/BasisColumnsBridge.lean)保持正交列与实际ONB的精确内积及四基存在性，并复用已有构造给完整ONB三基下界，不重复构造。

全局路线已有任意四完整基去相位/真实seed提取、U(2)闭参数/Taylor、精确seed框架、极分解与条件comparison z/L。G58加强前提的合同修订及同见证组合保持证据边界；zeroRs/N4并非零误差。仍缺真实20×13 Jacobian、近似中心与seed全覆盖、B保覆盖/C同源图可靠性、可靠算术及实际全域接受证书。132全根代数排除和Sun固定源候选→48域覆盖亦未闭合，不能把后者改称覆盖任意第二基。原始终点与成果类型保持，不认证首次解决或完整上界。

## 前沿调研的投入建议

2026-10-12 再核 [OpenAI266索引与公开scope（当时记录）](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#family-266)：范围说明同时关联两篇稿件，完整 N(6)=3 与公开 n≤5/Fourier 结论继续分开。DeepMind [OQP13/全部量子来源（当时记录）](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#deepmind-survey)与该结果部分同源，不能增加独立核验次数。

建议先保存/审阅已有成果，完整四基排除暂不作为默认扩张对象。新的投入应先得到实际代码/证书材料链、生成与检查成本的有据估计，或显著缩小全域计算的新结构。材料“未取得”不等于不存在；已有主张用计算辅助不排除解析路线。较弱公开 Lean 缺口本身不是无限续投理由。原合同/未完成义务仍留 [PR603 的权威研究包](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)，本轮不复制或吸收未合入源码。

## 规划连接

父 unit 为 `S4-OPEN-MUB6`，见 [GOALS/units/S4-OPEN-MUB6.json](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/units/S4-OPEN-MUB6.json)。完整工作链由 `S4-MUB6-MODELS / SEED-COVER / STAGE-A / REFINEMENT / STAGE-C / GLOBAL-CERTIFICATE` 表达；`S4-MUB6-LOCAL` 与 `S4-MUB6-ALGEBRAIC132` 保留独立局部/备用终点，不强加为主路线必需前置。详细精确ID、依赖、已有FQN和残余见唯一数学快照；GOALS不存运行状态或helper完成比例。

2012、Sun、OpenAI来源结果保持真实数学归属；三篇真实 QuantumAtlas paper ID 仍待绑定，依用户2026-10-12批准以固定书目及 `qatlas_id_pending` 暂收受限/部分覆盖，不造 `qa_`、不把原文主定理预填为已证。合同采用 `603:Gn` 与 `631:Gn` 独立编号，原终点不因融合而缩小。验证和执行证据在 [PR #603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)及被引用的 [PR #631](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631)；#631 已关闭且研究内容由 #603 融合保留，#603 是否吸收入库以当时 Ready/集成PR的真实状态为准。

问题、证据类别、约定终点或来源版本变化时，同 PR 同步卡片与 GOALS，保留既有冻结范围。核验完整后更新本入口与剩余规划，已知结果的普通后续形式化回到 GOALS/metadata。

<a id="frame-20261029"></a>
## 2026-10-29：沿原身份核清完整排除的证据义务

本节仅补充来源核对与接续入口，不改变题卡原有身份。完整目标仍为：证明任意四组六维复完整正交归一基（ONB）之间的六对互无偏约束不可同时满足，并结合已知三基构造下界给出 `N(6)=3`。本轮再次核对了 OpenAI 固定提交 [`fd4aeeb2`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/266.md) 的范围说明及 [`Main.lean`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/MutuallyUnbiased/Main.lean) 源码：该版本仅形式化到 Fourier 系数消失结果与 `∀n,Attainable n→n≤5`，并未覆盖完整的四基排除。基础 ONB 与互无偏定义并非缺口所在，真正的差额在于最终定理强度以及全域计算排除链的形式化闭环。

后续接续时，应先阅读唯一权威[数学快照](../pursuits/mub6/proof-plan.md)，再对照尚未合入的 [PR #106](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/106) 在提交 `9c8678c3cf09e9ebf8ae8838c5740414e451d74c` 处的[来源快照](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/9c8678c3cf09e9ebf8ae8838c5740414e451d74c/OPEN-QUESTIONS/mub6/proof-plan.md)。该候选分支已写出具体的 `20×13` Stage-A Jacobian、一般中心余项以及同输入排除桥接；因此，上文 `main` 分支快照中“仍缺真实 Jacobian”的表述仅反映主干状态，不能视为所有在途工作的现状。但未合入的候选材料仍不等于已合入主干或已完成全域证书验收；本次题卡增量亦不改写原研究工作区的当前路线。

本次提出的恢复首检验为：从原始任意四组基出发，无损提取同一个 Hadamard 矩阵 `H` 与对应 seed，完整核验单个实际正宽区间单元（box）的来源、分支定界保覆盖性、可靠区间算术以及与 Stage C 的同源性；在此基础上，定量估算全域证书生成与形式化检查所需的时间、内存、存储规模与数值位长。完整终点必须检验覆盖所有 seed 的实际有限证书，不得将针对局部证书的量词直接外推为全域覆盖，亦不得将原论文依赖的机器或编译器假设转化为额外的 Lean 公理。

若全域证书路线的计算或验证成本不可承受，则应保留既有的局部与条件性形式化成果，转而检验 132 维实坐标下的代数排除方法，或探索新的结构降维路线；但任何替代路线最终仍须无损归约回任意四组基的原始设定。此外，已知“仅跟踪逐元素模长的搜索树无法完成根排除”这一否定结论，应作为筛除无效路线的明确依据，不再重复加深同类搜索。本次更新不启动新研究、不运行证书检查，也不重新评定 A 级状态；当前推进路线与残余义务仍统一在原 pursuit 中单处维护。

[返回问题目录](README.md)。
