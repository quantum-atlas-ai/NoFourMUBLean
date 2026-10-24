# 六维 MUB：完整模型、归约与条件证书

长期研究包：[mub6](../../../OPEN-QUESTIONS/mub6/README.md)；唯一当前数学快照：[proof-plan](../../../OPEN-QUESTIONS/mub6/proof-plan.md)。公共入口为 `QuantumAlgorithm.OpenQuestions.MUB6`，两分支全部数学模块接入同一子聚合，`QuantumAlgorithm.OpenQuestions` 只导入该入口。既有 namespace/FQN 不改名：603接口主要在 `QuantumAlgorithm.MUB`，631接口在 `QuantumAlgorithm.OpenQuestions.MUB6`。

| 模块组 | 实际作用与边界 |
| --- | --- |
| [BasisColumnsBridge](BasisColumnsBridge.lean) / BasisModel / BasisMatrixBridge / UnitaryBasisBridge | 正交列↔实际完整ONB的存在性等价、精确内积运输及复用2012三基下界；不提供四基上界 |
| Model / Gauge / ComplexHadamardTriple / Linear | 原四基到三酉矩阵及132环境实坐标的无损等价 |
| FourBasisDephasing / HadamardSeedExtraction | 原任意四完整ONB→共同去相位真实H及共享seed/两消失和式；不是seed全覆盖 |
| Box / Cover / Column / Bilateral / Relative / Reduced* | 闭盒耦合叶可靠性、全部九个H边界及entry-only全根不可能接受 |
| CanonicalReconstruction / Centers / Cylinder / Symmetry | 固定T0显式邻域到两个局部柱；不覆盖原根 |
| Flatness / NegativeWeights / SeedFlatDirection / DirectionSupport / SharedJacobianSupport | 真实方向代数、共享抵消和支持界；真实20×13 Jacobian仍须构造 |
| PhaseTaylor / SeedPhaseEquation / SharedSeedPhaseEquations | 全实相位余项和同一九维能量的两个seed方程 |
| UnitaryParameterization / ClosedUniformBins / UnitaryCell* / UnitaryRadian* / UnitIntervalTaylor | 任意U(2)闭参数、实际四有限索引、真实两阶导数、sharp矩阵Taylor及全角酉性 |
| CompletionBlock* / ProjectedCompletionIdentity / CompletionDeficit / PolarComparator | 整体双Gram→真实分块、PSD/trace与实际polar比较；中心框架证书须真实供应 |
| SeedOperatorBound / SeedCenterOperatorNorm / CompletionOperatorBound | 实际Astar、中心闭式及实际D算子界，不输入期望范数结论 |
| SeedColumnFrameInverse* / ColumnFrameKernelComplement / ActualSeedFrames | 显式逆/精确逆范数、真实kernel框架存在及消失seed十证书；choice不等确定数值frame，精确seed不自动认证近似中心 |
| CompletionComparisonPieces / CompletionJointErrorStack / CompletionTwoSpanBound / CompletionPhaseCellZBound | 保正确产品方向、共享能量和三块平方和；真实polar→生成单元→完整条件z |
| CompletionComparisonOperatorBound / CompletionComparisonMidpointConsumer | 真实rowblock L/D/DPK三界及修订前提的midpoint消费者；原G58完整类型更正见研究合同 |
| [CompletionComparisonJointConsumer](CompletionComparisonJointConsumer.lean) | 同一polar、四索引、U/Dcomparison上的cell/z与三算子界；不拼接独立存在性，不交付accepted cover |
| [CompletionVanishingSeedJoint](CompletionVanishingSeedJoint.lean) | 消失seed十证书→**推导**（非假设）联合消费者全部中心证书，公开输出保留GB/GC规范Gram逆公式；Rs<1统一给q<6；仍非accepted cover |
| VanishingSeedZeroCell | 精确消失seed十证书→zeroRs/N4生成cell；误差为3π/2，不是零误差 |
| Phase* / RationalPhase / Direct* / PhysicalPhaseCover | 48行内核有理算术、连续域几何及闭相位表示；候选全覆盖仍须证明 |
| Root* / RationalKrawczyk / PolynomialBounds | 真实导数、保根收缩及闭覆盖树；原题消费者仍需真实源包围与整个根的接受树 |
| SignedSeedFrames / Slabs / CellCover / SourceCover | G32的真实signed源闭球与48个mixing索引拒绝；仍保留真Hadamard补全 |
| SignedSeedFlatEnergy / FiniteCenters / FiniteSourceCover | G33相关残差平方和、八个酉符号中心、实际下块半径约0.776；不是全源排除 |
| SignedSeedGridFreePolar / SharpRounding / GridFreeCenters | G34连续polar下块<1/16与小残差1/5舍入，真实下块进八中心之一<1/4；不输出完整H相位半径 |

来源绑定结果分别保留在 [2012 Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)、[Sun Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/MutuallyUnbiasedBasesCommonStatesCompletionAndExtensionObstructions2026/README.md)与[OpenAI Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/TheMaximumNumberOfMutuallyUnbiasedBasesInDimensionSix2026/README.md)。Sun有限图/数据与48域中心不认证全部候选覆盖；OpenAI Global*保ONE共享source/两不交O六团/36跨U边，不是Sun no-third。Papers→OpenQuestions/Tests/研究包反向导入禁止。

2019 [Frobenius core](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/SamplingBasedSublinearLowRankMatrixArithmeticFrameworkForDequantizingQuantumMachineLearning2019/EvenSVTFrobeniusCore.lean)只公开既有私有证明的薄wrapper；2017 [Taylor辅助](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/QuantumLinearDifferentialEquations2017/Theorem5V2Aux2.lean)直接复用固定half-plane界。二者已有真实论文身份不被混作MUB来源，新增MUB桥不扩大整篇算法coverage。

严格回归归 [verification/Tests](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)，保留两套原消费者、全binder绑定、真实非实/端点/零半径fixture以及新增完整模型/同cell组合回归。既有验证只绑定原实际版本，当前组合必须重验，不使用本机私有 `MUB6Research` 图。

论文统一身份与coverage缺口见研究包；不将源级组合、局部编译、公理打印或有限数据接受称作 `¬FourBasesExist` / `N(6)=3`，不为绕过metadata移走有明确来源的成果。已有成果按[吸收清单](../../../OPEN-QUESTIONS/mub6/absorption.md)整理；实际来源准入、当前版本验证及合并状态由PR记账，不提前宣称main入库。G32/G33的完整通用类型另由 `Tests.MUB6AbsorptionRegression` 绑定；完整H半径草稿保留为研究材料，不是本目录的已证接口。
