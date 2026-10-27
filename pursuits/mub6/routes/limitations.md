# 路线限制、更正依据与重启条件

本页只保存可复用的数学诊断，不是失败流水。父目标始终是任意四组六维复完整基的排除；固定例子、松弛矩阵与缺失材料都不能推翻或完成该目标。当前路线及残余见 [proof-plan](../proof-plan.md)，原合同保留 [603](../card.md) 与 [631](../contracts/pr631.md) 的编号域和版本关系。

## A. 已有证明否定的搜索方案

### 只用逐元素模长，不管耦合 Gram 约束

[entry-only 限制定理](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/MUB6EntryOnlyLimitation.lean)的 `QuantumAlgorithm.MUBCover.entry_only_root_never_accepts` 对所有有限分裂树成立。一个所有 entry 均为 `√(1/6)` 的松弛点始终满足逐元素条件、处于根域，树覆盖必须留住它；它另证非酉，绝不是四基反例。

**结论：这一版叶规则增加分裂深度也不能完成全根。** 重启必须增加真实列 Gram/相对矩阵等耦合叶规则，不能仅增搜索预算。132坐标路线本身未被否定。

### 将 Sun 的指定源 no-third 结论推广到任意第二基

[精确三基构造](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/CanonicalProductBases.lean)已经给出支持第三基的第二基实例。Sun 的48域几何连三个两两正交向量也排除，因此这些源的全部候选不可能都落入该指定48域。

**结论：Sun 全候选→48域覆盖只能在满足其条件的指定源证明，不能全称推广。** 全球四基排除应排除两个额外基的兼容组合；[同源两六团接口](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/TheMaximumNumberOfMutuallyUnbiasedBasesInDimensionSix2026/MUB6GlobalTwoCliques.lean)与 Sun no-third 是不同量词。

## B. 不能采用的代数或接口推理

### 负权二次项符号

实际项是 `−Σ y |Z|²/2`，正确控制为 `−y≤m`。取 `y=−1,Z=1` 时该项为 `1/2`；若误用 `max(y,0)=0` 就得到错误上界。正确接口见 [NegativeWeights](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/NegativeWeights.lean)。这是错误不等式的反例，不是源论文反例。

### 将合并支持界当 flat-only 支持界

seed 与 flat 线性项可取 `−1`、`+1`，合并为0，而 flat 本身不是≤0。原二十行转置支持必须保共同抵消；只有 seed 权重为0或另有独立 flat 界才可套 flat-only 接口。[共同方向](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SeedFlatDirection.lean)与[转置支持](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SharedJacobianSupport.lean)保留这一差别。

### 两个存在性结果不是同一见证

G53 返回存在某 midpoint 及距离界，旧 G58 返回存在某 midpoint 及算子界；分别调用不允许直接合成一个具有两种性质的 midpoint。正确做法是在一次 G53 `obtain` 后保留 V、四索引、cell/z，再对该同一 U 调 G55/G57。对应[联合消费者](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionComparisonJointConsumer.lean)与[严格类型绑定](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)明确保同一见证。本轮实际验证证据仅记 PR。

### 旧 G58 的 C 侧核条件缺失

[旧冻结版本](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/49c0c8d58cb812299f9ab851243f929e915be08b/OPEN-QUESTIONS/mub6/card.md#L1181-L1235)只要求 `KC†KC=I`，不要求 `C0†KC=0`。新631源码显式增加该条件、GC 及其投影/范数证书，却只更新了合同文字。它是**加强前提的合同修订**，不能称旧合同原样完成。

精确纸面反检可取 [zeroSum 实际 fixture](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)：`a=−1,b=c=(1,1,−1,−1),s=0,Rs=0,mB=mC=2,N=4`。此时 `B0 B0†=C0†C0=4I`、`E0†E0=2I`，取 `GB=B0†/4`、B核正交框架 KB，而取旧合同允许的 `KC=C0/2`。记 `P=C0 C0†/4`。对任何酉 U：

- `Ds Ds†=2P`，`Dk Dk†=6P`；B核给两交叉项为0。
- `D D†=8P`，`R R†=12P`，故 `‖D‖=√8`、`‖R‖=√12`。
- 旧合同两个 max 上界都是 `√6`，因此旧前提不足。

这是源级精确代数诊断，**未另提供 Lean 反例定理或公理审计回执**；不能把它报成新形式化成果。修订合同现在显式收紧 C 侧，保留旧版链接、实际新类型和前提供应义务；不更改原任意四基终点。

## C. 仅受阻、未闭合或范围不够，不是数学否定

| 路线/材料 | 精确障碍 | 可恢复条件 |
| --- | --- | --- |
| OpenAI 原样复跑 | 未取得固定七 C++、runner、extraction、完整执行档案及指令级算术/编译证据 | 新的一手固定材料与完整 provenance；不能反复把相同404当新进展 |
| 独立 seed/Stage A | 真实20×13 Jacobian、近似中心认证与实际接受单元仍须接通 | 从实际方程给导数/余项，检查真实非零宽单元及排除余量 |
| 精确消失 seed 框架→近似中心 | 前者的`1/√2` margin未自动覆盖离开消失方程的存储中心 | 定量稳定性或逐中心可靠Gram/inverse证书 |
| G59→G57 | ~~G59内部用canonical GB，公共存在输出未显式保留公式~~ 已在联合链路闭合：[消失seed联合推导桥](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionVanishingSeedJoint.lean)从G56构造路径推导全部中心证书，GB/GC规范公式字面进入公共输出 | G59自身存在输出保持原样；近似中心仍不在推导范围内 |
| 132坐标代数/闭盒 | 尚无完整多项式排除或全根接受树 | 新耦合叶、完整精确代数恒等式或实际接受证书；未证不是不可行 |
| Sun固定源全相位覆盖 | 几何48域可靠性已在，但全部实际候选→48域未闭合 | 对该真实源给静态包围、完整闭phaseRoot保根树和接受数据 |
| 全局B/C及执行 | 保覆盖细化、同源保边、所有未决与fallback终结、实际所有分片缺口 | 保守检查器与全域真实数据；cap/超时/未决永不作为排除 |
| 来源准入 | 三篇MUB来源真实统一身份、标签及coverage尚未完成 | 真实身份匹配与完整类型/来源复核；不造ID或移目录绕门禁 |

固定T0、两个局部柱与有限U(2)网格都是有价值结果，但范围不够不等于路线失败。合成字节审核、中心残差或 all-ones 小盒只能测试工具，不能升级为真实 MUB 全域排除。原材料缺失也不证明 OpenAI 数学结论错误。
