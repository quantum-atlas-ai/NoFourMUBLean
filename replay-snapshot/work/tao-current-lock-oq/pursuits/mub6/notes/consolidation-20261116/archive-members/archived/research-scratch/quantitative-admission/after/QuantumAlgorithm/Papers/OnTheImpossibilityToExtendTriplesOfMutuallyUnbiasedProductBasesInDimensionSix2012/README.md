# McNulty–Weigert 2012：规范乘积三基的不可扩展性

来源：Daniel McNulty、Stefan Weigert，*On the Impossibility to Extend Triples
of Mutually Unbiased Product Bases in Dimension Six*，
[arXiv:1203.6887v2](https://arxiv.org/abs/1203.6887v2)，2012-10-01；
International Journal of Quantum Information 10, 1250056，
DOI [10.1142/S0219749912500566](https://doi.org/10.1142/S0219749912500566)。

## 精确范围

`CanonicalUnextendibilityRestricted` 对应 Theorem 1 的固定直接乘积 T0 实例，
T0 与具体 qutrit 矩阵见原文 pp.3–4、Eqs.(1)–(4)。
三基由 CanonicalProductBases.lean 的明确矩阵给定。
候选扩展向量遍历全部 C⁶，不要求乘积态，不使用有限相位或浮点容差。
当前不包括间接乘积 T1、所有乘积三基的分类，或任意四组 MUB 的不存在性。

## 实现

`CanonicalCertificate.lean` 保存精确有限代数恒等式证书；每一步由 Lean 核验，
外部计算机代数的成功标志不属于证明前提。`CanonicalBridge.lean` 从真实复内积
导出证书条件；`CanonicalUnextendibilityRestricted.lean` 以已证全局相位缩放
消去首坐标相位，并闭合配对的 Statements 合同，无需再提供待求的覆盖证书。
`Results.lean` 为聚合入口；严格消费者在 `ci/Tests/MUB6CanonicalRegression.lean`。

该结论是已知结果的受限形式化，不主张数学新颖性。原文使用解析证明；本目录
采用独立的精确代数证书路线，未声称复现原文全部证明或完成整篇论文形式化。

## 原件与登记边界

固定原件为 arXiv 1203.6887v2（12页，2012-10-01）；PDF SHA-256：
`643a51265a3088e028c19e5389035aeb5a2e7eb7b8f83e7e1b3027fc559cde4b`。
已对照 pp.3–4 的 T0、Eqs.(1)–(4) 和 Theorem 1；这里的代数证书不是
原文解析证明的逐行形式化，也不声称核完论文其余结果。

QAtlas 注册表身份仍待绑定，不自行生成 qa_ id，不预填整篇覆盖。
因此独立 Lean 构建和严格消费者通过不能替代包含身份登记的全库门禁；
具体尝试、验证与补齐状态只在同一研究 PR #603 中记录。

## 连续扰动下的稳定排除

`CanonicalStability.lean` 从上述已证固定实例和有限维紧致性推出：存在正半径，
使该规范三基的一个开放邻域内，任何归一化复向量都不可能同时无偏于所有基向量。
邻域中的配置不要求保持乘积形式；因此结果不是只排除一个孤立的精确配置。

通用连续残差、紧致集上的正下界和邻域保持性在 Foundations/Core/MUBRobustExtension。
这里是普通紧致性推论的形式化，不声称数学新颖性。半径仅证明存在，尚未给出
可执行有理下界；本邻域不能代替覆盖全部任意三基配置的全域证书。

## 显式数值邻域（有限证书的定量推论）

`CanonicalQuantitativeCertificate` 把既有有限代数恒等式逐步转成复范数界。
所有系数以精确有理数估计、向上取整到明确整数；每一步的恒等式与界均由
Lean 核验。最终系数为 C=93429342244：若全部15个输入残差范数≤η，
则 1≤Cη。`CanonicalQuantitativeBridge` 将其接到实际平坦复向量的H/K内积。

`CanonicalQuantitativeNeighborhood` 给未归一化H,K的逐元素闭邻域
δ=1/20180737924704。振幅内积扰动界为108δ，且C·108δ=1/2，故不可能
存在共同无偏扩展向量。这个结论不要求邻域内矩阵保持乘积形式。

`CanonicalQuantitativeFamily.canonical_no_four_within_explicit_radius` 回到原始
`IsFamily`：任意四基候选的前三基，每个复系数距固定规范三基≤
τ=1/423795496418784 时，四基MUB条件不成立。前三基均可扰动，第四基任意。
第一基的实际酉矩阵给共同坐标变换；变换后距离≤7τ，去归一化因子≤3，
故21τ=δ。精确三基构造仍是非空参照，不把结论写进输入定义。

该数值界保守且很小，不声称最优、首次数学发现或覆盖全部三基空间。
它不是原文标号定理的新身份，而是已核固定实例证书的定量形式化推论。
未在本结果中证明远离这个邻域的任意四基不存在，也未生成全域覆盖证书。
生成器和失败实验保留研究临时目录，不作为可信前提；正式源码只包含可重查证明。
