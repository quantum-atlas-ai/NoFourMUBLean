# OpenAI seed / Stage A：实际方程与可靠局部排除

所属工作 unit：`S4-MUB6-MODELS`、`S4-MUB6-SEED-COVER`、`S4-MUB6-STAGE-A`；全局后继为 `S4-MUB6-REFINEMENT`、`S4-MUB6-STAGE-C` 与 `S4-MUB6-GLOBAL-CERTIFICATE`。唯一当前数学状态见 [proof-plan](../proof-plan.md)，完整 `631:Gn` 类型见 [合同](../contracts/pr631.md)。本页保存数学推导与复用关系，不记录执行流水。

固定科学来源为 `openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`，尤其 `seed`、`completion:directional-exclusion`、`completion:polar`、`completion:L-bound` 及 phase-cover；[来源审核边界](../sources/README.md)与 [631 原源审](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631#issuecomment-6103956277)区分原件、完整原程序和实际执行。没有原程序时，本路线是独立重建与形式化，不称原样复跑。

## 1. 原始四基到同一个真实 source

[完整基表示](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisMatrixBridge.lean)与[四基去相位](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/FourBasisDephasing.lean)从实际四个完整 ONB 返回共同坐标、全部酉及相对 Gram、标准首基与一个真实去相位第二基 H。H 用未归一化约定，满足两向 Gram 为 `6I`、所有 entry 模方为 1、首行/首列为 1。

[seed 提取](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/HadamardSeedExtraction.lean)从同一个 H 的 `2+4` 分块抽取共享 `a=H11`、尾部 b/c、三块 E/B/C 的精确匹配及两个 `1+a+Σb=0`、`1+a+Σc=0` 和式。行用 `HH†(1,0)`，列用 `H†H(0,1)`，共轭方向不能互换。此表示不提供圆周排序、最大 gap 处理或有限 seed 全覆盖。

## 2. 二十个实际方程，而非任意矩阵支持界

四个 seed 实方程来自两个复和式；十六个 flat 方程来自 D 块的每个 entry。对实际 `D′=D+J+R`，平坦条件给出

`(normSq D−1)/2 + Re(conj D·J) + Re(conj D·R) + normSq(J+R)/2 = 0`。

负权二次项为 `−Σ y·normSq(J+R)/2`，必须用 `−y≤m`、`m≥0` 才能界为 `m z²/2`。共同线性支持来自所有二十行：seed 与 flat 的线性项可以抵消，不能把合并支持界无条件套给 flat-only 部分。严格违反才排除，等号仍可能可行。对应核心为 [SeedFlatDirection](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SeedFlatDirection.lean)、[DirectionSupport](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/DirectionSupport.lean)和[SharedJacobianSupport](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SharedJacobianSupport.lean)。

共享九相位用 `s0` 表示 a、四坐标表示 b、另四坐标表示 c；a 的能量只计一次。相位余项复用已登记的 [2017 half-plane Taylor 辅助](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/QuantumLinearDifferentialEquations2017/Theorem5V2Aux2.lean)的实际导入接口，给全实角的 `t²/2`；具体导入模块以 [PhaseTaylor](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/PhaseTaylor.lean)为准。两个 seed 余项的支持界与共享索引已形式化，但真实二十行 Jacobian 仍须从实际 comparison 方程构造，不能把一个任意 `20×13` 矩阵当完成。

## 3. 全 U(2) 闭参数、四索引与真实 Taylor

[任意酉参数化](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/UnitaryParameterization.lean)通过 determinant 相位、SU(2) 形与 arccos 构造闭参数，不除矩阵 entry，保留零 entry 与端点。[闭 bins](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/ClosedUniformBins.lean)专门将最右端点送入最后一个合法 bin。[单元覆盖](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/UnitaryCellCover.lean)的四索引大小为 `N/2,N/4,N,N`，需 `N>0`、`4∣N`。

弧度矩阵的两阶真实导数保留 `x±z`、`x±w` 和混合项；cycle 到 radian 明确乘 `2π`。四复 Euclidean 范数与 entrywise Frobenius 等范数；带权 FTC 积分 `(1−τ)M` 保留 sharp `1/2`。实际 [矩阵 Taylor](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/UnitaryCellTaylor.lean)给位移 `√6 h` 与余项 `√42 h²/2`。[Taylor 覆盖](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/UnitaryCellTaylorCover.lean)对任意 U(2) 实际生成四有限索引、midpoint、弧度位移和两界；`h=π/N`。这不是所有 seed 的覆盖，也不是一个已接受排除单元。

## 4. 真实框架、亏损与 comparison 距离

[整体块 Gram](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionBlockGrams.lean)保全部 cross 约束。[共享位移能量](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SeedBlockDisplacement.lean)将 E/B/C 三块误差平方压到同一九维球。实际界为 `A*=min(2,‖E0‖+Rs)`，中心闭式 `‖E0‖=√(2+‖1+a‖)`，实际 D 算子范数不超过 `√6`。

[亏损迹量化](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionPhaseDeficitBound.lean)由真实 H、相位匹配与中心证书推出 PSD 与

`q=Rs²(1+(A*²+6)/mC²)`。

迹界本身不需 `q<6`；接[实际 polar 比较](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/PolarComparator.lean)时才需要该阈值。正交投影三块的 Frobenius 平方和不要求左右投影交换；下四行实际 R 的范数恰为 `√6`，将两误差 stack 后保留准确联合常数，不能先分别 triangle 再多花 `√2`。

对 `M=(ones,p)`，实际 Gram 的行列式是 `16−‖Σp‖²`；正 gap 给显式逆，逆框架范数为 `1/√(4−‖Σp‖)`。零和合法，不除 `Σp`。[核框架存在](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/ColumnFrameKernelComplement.lean)由 Gram determinant 可逆、surjective、rank-nullity、真实 kernel ONB 返回 K 的正交/核/补投影证书。数学 choice 不等于确定数值或连续选框架。

[精确消失 seed 框架](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/ActualSeedFrames.lean)给 B/C 十证书与逆界 `1/√2`；B 侧使用 conjugated b，C 侧使用 c。该 margin 不自动适用于近似存储中心，后者须独立认证。

[完整条件 z](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionPhaseCellZBound.lean)真实调用亏损→polar→四有限索引，并对其 midpoint comparison 给

`z ≤ √((Rs(√6+A*)/min(mB,mC))² + (6π/N+p)²)`，

`p=q/(√6+√(6−q))`。

[源算子界](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionComparisonOperatorBound.lean)在同中心/框架与酉 U 下给

`L=max(√6,‖C0‖√(1+(‖E0‖/mB)²))`、D 的 max 界与 `‖D PK‖=√6`。

[原 generated midpoint 消费者](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionComparisonMidpointConsumer.lean)保留其 FQN；[联合消费者](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionComparisonJointConsumer.lean)保留一次取得的 polar、四索引、cell、z 与三算子界，避免把两个独立存在性见证拼接。修订前提与完整类型关系见 `631:G58` 合同。两者仍要求真实中心证书，不输出实际 accepted cover。

[zeroRs 桥](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/VanishingSeedZeroCell.lean)用精确消失 seed 的十证书、`s=Rs=0,mB=mC=√2,N=4` 调 z 结果。预算仍为 `3π/2`，不是零误差。

GB 公式缺口已按下述方式闭合：[消失 seed 联合推导桥](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionVanishingSeedJoint.lean)在**联合**链路上从 G56 构造路径推导（而非假设）全部中心证书——`GB=B0ᴴ(B0B0ᴴ)⁻¹`、`GC=C0(C0ᴴC0)⁻¹` 作为公共输出字面保留，kernel/投影/逆/范数证书与 polar、cell、z、三算子界一次取得；`Rs<1` 统一给 `q<6`。G59 自己的存在输出不改动。注意：真实 π/3 fixture 半径 `π/3>1` 在 `√2` margin 下**过不了** `q<6`（精确 seed 比通用 mC=2 更紧），正半径实例取 `Rs≤1/2`。近似存储中心仍不在该推导范围内。

## 5. 后继必须消去的真实义务

1. 接上实际 comparison 方程的 `20×13` Jacobian、transpose 系数及同单元可靠余项；不能永远把 A 当任意输入。
2. 从合法源覆盖全部 seed、闭边界与退化，认证近似中心框架、逆界以及实际检查数据。
3. 做一个有正排除余量、非零宽度的真实单元：生成→可靠检查接受→整个单元排除。中心点、小残差或 all-ones 测试不够。
4. 接 B 保覆盖细化及同源 C 全候选球/边/两六团检查，再接受所有初始记录、未决后继与最终分片。
5. 完整源登记与范围审阅、当前组合严格回归/公理检查、全域实际证书分别验收。原题仍是任意四基，不以 helper 数量或单元试点完成替代。
