---
slug: mub6
title: "Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space"
title_zh: "六维复空间中四组 MUB 的存在性与完整排除证书"
dev_unit: S4-OPEN-MUB6
status: pursuing
primary_topic: mathematics/structures
---

# Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space

中文题名：六维复空间中四组 MUB 的存在性与完整排除证书。

## 提出背景与来源

本卡沿用既有问题，在本仓中的可追溯引入记录为 [2026-10-19 的提交](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/17b63d4e771e7635262a7575c5a8bd6cabaff24b/docs/open-questions/S4-OPEN-MUB6.md)。该记录仅标明卡片进入本仓的版本，不代表原始文献提出该问题的日期。题义、来源与提出动机保留在下文及所引材料中。

## 研究入口

[进入 pursuit 工作区](../pursuits/mub6/README.md)。本卡保留问题的提出背景与身份关联；下文原卡中的路线与阶段叙述按迁移前版本保留，仅作历史背景参考。当前研究路线、关键障碍与成果均由工作区维护。

类型：open-question-card。主系列：量子信息数学与构造工具。对象：量子测量基的存在性与极值。证据类别：近期证明主张待核。当前研究入口：独立核验与完整形式化；精确证书改进另作待源审的研究线索。

## 论文与来源

- [Mutually Unbiased Bases in Composite Dimensions – A Review](https://arxiv.org/abs/2410.23997v2)，Daniel McNulty、Stefan Weigert；固定版本 2410.23997v2（2026-03-26），发表于 [Quantum 10, 2051](https://quantum-journal.org/papers/q-2026-04-01-2051/)（2026-04-01）。用于历史开放状态、已知构造、受限排除与等价表述。
- [Five Open Problems in Quantum Information Theory](https://doi.org/10.1103/PRXQuantum.3.010101)，Paweł Horodecki、Łukasz Rudnicki、Karol Życzkowski，PRX Quantum 3, 010101（2022-03-03）。其问题 2（作者明确提出）即「构造六维至少四组 MUB，或证明 $\mathbb C^6$ 中不存在七组 MUB」；2026-10-29 注入批次核读 §II.B 全文，作为该问题的早期规范表述与历史定位来源并入本卡，不改变当前独立核验终点。文内转述的构造/排除状态以本卡固定来源为准。
- [IQOQI 开放量子问题集](https://physicsproofs.org/database?tag=iqoqi-open-quantum-problems&per-page=100)（physicsproofs.org 镜像）条目 [#13「Mutually unbiased bases」](https://physicsproofs.org/item/13)，2026-10-29 注入批次并入：同题（非素数幂维数的完全 MUB 组存在性；六维为最小非素数幂情形即本卡终点）。镜像状态 Open in cited source（2026-07-20 巡查），并注记 2026-10-05 部分进展（按镜像巡查转引，未核原文；与本卡固定来源的 OpenAI 主张分别核验，不互相背书）。条目详情页未读；其「一般非素数幂维数」措辞严格包含本卡范围，本卡不据此外扩终点。
- [The maximum number of mutually unbiased bases in dimension six](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf)，OpenAI；标题日期 2026-09-24，固定仓库版本 `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`。Theorem 1.1 声称在 Appendix A 的算术/编译条件下排除任意四组 MUB，得到 $N(6)=3$；该版本 §7 采用 2026-10-04 UTC 的完整重跑主张。
- 配套 [Lean 范围说明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/266.md) 与实际 [Main.lean](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/MutuallyUnbiased/Main.lean)。实际入口结论包括 Fourier 结果及 `∀ n, Attainable n → n ≤ 5`，范围说明明确排除完整 $N(6)\le3$ 的计算机辅助论证。

## 证据与范围

来源核对日期：2026-10-11。此前源审：综述核读摘要及 §§2.3、4.1、7、10 的相关内容；预印本核读 PDF pp.1–5、49–58（§7、结论及 Appendix A.1–A.2），并核上述范围说明与 Lean 入口、模型及 Bounds 声明。未审完 76 页全部几何估计，未执行原计算或构建上游 Lean 全部依赖。本卡登记不认证预印本正确，也不宣称数学问题目前仍无人解决。新增核读同固定 commit 的 execution、seed 及 Appendix A 指定段的 LaTeX 原件，未把此项说成重新渲染核读 PDF。完整仓库按未截断子树核查后，仍未取得原文所称七个 C++ 程序、runner、提取清单与完整运行档案；所查明确路径返回 404，缺口仅限所查发布位置，不反证原数学主张。详细来源范围见 [研究 PR 的固定源证据](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631#issuecomment-6103956277)。

固定预印本 PDF 为 817,737 bytes，SHA-256 为 `b4cc74c840c902494d589b51c8e9706490f37cf2735e69a0486122131c6b7446`。原文引用 `verification/code/`、运行 archives 与 `verification/REPRODUCE.md`；本次未从固定发布目录取得对应完整材料。应先定位并锁定原文所称代码和运行数据，再判断可复跑范围。数值运行、作者完整证明主张、独立审核与完整形式化是不同证据层次；较弱 Lean 覆盖不推翻原证明，也不证明原数学问题仍开放。

## 原始命题

在 $\mathbb C^6$ 中，令 $B_r=(b_{r,1},\ldots,b_{r,6})$ 为正交归一基。是否存在四组基，使

$$
\forall\,0\le r<s<4,\quad\forall\,1\le i,j\le6,\qquad
|\langle b_{r,i},b_{s,j}\rangle|^2=\frac16\,?
$$

正面结论须给满足全部六对约束的精确构造；否定结论须排除任意四组复基。已有三组构造，因此完整否定结论连同该构造给出最大数 $N(6)=3$。

经共同酉变换可取 $B_0=I_6$，其余基对应酉矩阵 $U,V,W$，所有元素以及 $U^\dagger V$、$U^\dagger W$、$V^\dagger W$ 的元素模方均为 $1/6$。第二基对应任意复 Hadamard 矩阵，不能将其限制为 Fourier 族或已知参数族。默认复空间；实空间、近似无偏和有限相位集合是不同问题。

## 当前研究终点

当前入口是对固定预印本完整排除主张的独立核验与形式化，按启动时选定的范围冻结合同：取得所需材料，核算术与全局排除链，最后证明任意四组不存在，并以已有三组构造闭合最大数结论。基线复现与核验成果分别记账，不称首次数学解决。

可另行源审的研究线索是：将依赖特定 binary64/编译器条件的排除链转为有理数或严格区间证书和可独立检查的 Lean 验证器，明确其可信基、生成/检查资源及到原始命题的完整桥。该线索是本仓推导的候选，尚未核同等结果是否已有；新颖性确认后才按新增证书或实现结果报告。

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

长期研究包为 [mub6](../pursuits/mub6/README.md)；唯一详细当前数学快照为 [proof-plan](../pursuits/mub6/proof-plan.md)，逐 G 合同及实际模块/Tests 入口由该研究包导航。

已经有精确三基构造、固定2012 T0对任意扩展向量的排除、显式局部半径 `1/423795496418784`、两个非空132维柱形排除区、48连续角度域的几何障碍以及条件性可靠覆盖检查器。这些不是任意四基不存在性。

原题已通过 `QuantumAlgorithm.MUB.fourBasesExist_iff_linear132` **无损等价**于保留全部Gram/单位模/交叉重叠方程的132实坐标可行性；环境坐标减少不表示已证明可行域为空。[完整模型桥](../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisColumnsBridge.lean)保持正交列与实际ONB的精确内积及四基存在性，并复用已有构造给完整ONB三基下界，不重复构造。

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
