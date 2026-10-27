# 六维 MUB：完整模型、归约与条件证书

长期研究包归档于 [OPEN-QUESTIONS/mub6](../../../OPEN-QUESTIONS/mub6/README.md)，唯一当前数学进展快照参见 [proof-plan](../../../OPEN-QUESTIONS/mub6/proof-plan.md)。本模块的公共入口为 `QuantumAlgorithm.OpenQuestions.MUB6`，两分支的全部数学模块均已接入该统一聚合接口，上层 `QuantumAlgorithm.OpenQuestions` 仅导入该入口。为保证接口向后兼容，既有命名空间与完全限定名（FQN）保持不变：PR #603 引入的接口主要位于 `QuantumAlgorithm.MUB`，PR #631 引入的接口位于 `QuantumAlgorithm.OpenQuestions.MUB6`。

| 模块组 | 实际作用与边界 |
| --- | --- |
| [BasisColumnsBridge](BasisColumnsBridge.lean) / BasisModel / BasisMatrixBridge / UnitaryBasisBridge / [MUB6ExclusionCoverageBridge](MUB6ExclusionCoverageBridge.lean) | 建立正交列矩阵与实际完整正交归一基（ONB）存在性的严格双向等价，实现精确内积运输，复用 2012 年的三基存在性下界；在完全相同的输入矩阵与候选态上，正式打通 `dephasedFourBasisHadamard b`、Frobenius 中心球扰动 `CenterPerturbedCandidate` 与 `MUB6Root`/`MUB6Global` 排除端点，并通过量子态置换等变性将 signed seed 闭球全部 8 个酉中心的 Stage C 球图排除严格归约为单一标准 Fourier 中心 `SignedSeed.canonicalCenter`（`no_complete_four_bases_of_signed_seed_canonical_ball_graphs`）。边界：不提供任意四基不存在的无条件上界证明。 |
| Model / Gauge / ComplexHadamardTriple / Linear | 完成从原始四基相容性到三组酉矩阵及 132 个实环境坐标的无损等价约化。 |
| FourBasisDephasing / HadamardSeedExtraction | 证明任意四组完整正交归一基均可联合去相位至真实规范 Hadamard 矩阵 $H$，并提取共享 seed 向量与两个关键消失和式。边界：不保证对所有合法 seed 构型的全域覆盖。 |
| Box / Cover / Column / Bilateral / Relative / Reduced* | 确立闭盒耦合叶的可靠性边界，验证全部 9 个 Hadamard 边界条件，并证明仅依赖矩阵元的 entry-only 覆盖树不可能在全局根上被接受。 |
| CanonicalReconstruction / Centers / Cylinder / Symmetry | 建立固定 $T_0$ 显式邻域至两个局部圆柱的正则重构与对称性约束。边界：覆盖范围不包含原始代数多项式的全域根。 |
| Flatness / NegativeWeights / SeedFlatDirection / DirectionSupport / SharedJacobianSupport / [StageAConcreteJacobian](StageAConcreteJacobian.lean) | 实现真实平坦方向代数与共享项符号抵消；显式构造 20×13 实 Stage-A Jacobian 矩阵 `stageAJacobian`，验证其与第 0 行耦合的 9 个 seed 列存在精确代数抵消；在 signed seed 的小混合角条带（$j.\text{val}\le 23$）、大混合角条带（$40\le j.\text{val}<64$）以及全部 48/64 拒绝混合角切片（`SignedSeed.rejectMixing j = true`，$R_s=1/32, h=\pi/256$）上给出统一排除证书，并证明一致有理排除余量 $37/768 > 0$（`signed_seed_rejected_cell_stage_a_excluded`）。边界：对一般非消失 seed 中心的全覆盖仍有待进一步推广。 |
| PhaseTaylor / SeedPhaseEquation / SharedSeedPhaseEquations | 建立全实相位 Taylor 展开的高阶余项界，以及作用于同一九维能量泛函的两个实 seed 约束方程。 |
| UnitaryParameterization / ClosedUniformBins / UnitaryCell* / UnitaryRadian* / UnitIntervalTaylor | 实现任意 $\mathrm{U}(2)$ 闭参数化、四重有限索引离散化、两阶实导数界、紧致矩阵 Taylor 展开估计与全局酉性保持。 |
| CompletionBlock* / ProjectedCompletionIdentity / CompletionDeficit / PolarComparator | 证明整体双 Gram 矩阵的正交分块恒等式、半正定性（PSD）与迹范数性质，构造实际 polar 比较器。边界：中心框架证书须由具体输入显式提供。 |
| SeedOperatorBound / SeedCenterOperatorNorm / CompletionOperatorBound | 严格建立伴随算子 $A^*$、中心闭式构造及算子 $D$ 的有界性，不引入未经证明的期望范数假设。 |
| SeedColumnFrameInverse* / ColumnFrameKernelComplement / ActualSeedFrames | 给出列框架显式逆与其算子范数的精确估计，证明核补空间框架的存在性，并提供消失 seed 对应的十组显式证书。边界：选择公理（choice）不等同于数值可计算框架，精确 seed 证书不自动认证近似中心。 |
| CompletionComparisonPieces / CompletionJointErrorStack / CompletionTwoSpanBound / CompletionPhaseCellZBound | 保持乘积流形的切向几何、共享能量守恒与三块平方和分解；基于实际 polar 比较器推导生成单元并建立完备条件 $z$ 范数界。 |
| CompletionComparisonOperatorBound / CompletionComparisonMidpointConsumer | 建立行分块 $L$、$D$、$DPK$ 的三项严格范数界，并提供基于修正前提的中点（midpoint）消费者定理（原 G58 完整类型定义修正参见研究合同）。 |
| [CompletionComparisonJointConsumer](CompletionComparisonJointConsumer.lean) | 在统一 polar 比较器、四重有限索引与 $U/D$ 比较映射下，综合单元条件 $z$ 界与三组算子界。边界：不负责拼接各模块的独立存在性，不直接交付已接受的全域覆盖（accepted cover）。 |
| [CompletionVanishingSeedJoint](CompletionVanishingSeedJoint.lean) | 基于消失 seed 的十组证书，**形式化推导**（而非公理化假设）联合消费者所需的全部中心证书；公开输出保留 $G_B/G_C$ 规范 Gram 逆闭式公式；对所有 $R_s < 1$ 统一验证 $q < 6$。边界：依然属于条件性接口，未形成已接受的全域覆盖。 |
| VanishingSeedZeroCell | 基于精确消失 seed 十证书推导对应 zeroRs/N4 生成单元。边界：单元误差上界为 $3\pi/2$，并非零误差。 |
| Phase* / RationalPhase / Direct* / PhysicalPhaseCover | 给出 48 行内核的有理算术实现、连续域几何流形与闭相位紧致表示。边界：候选态全覆盖定理仍待严格形式化证明。 |
| Root* / RationalKrawczyk / PolynomialBounds | 建立精确导数估计、保根区间收缩（Rational Krawczyk）与闭覆盖树算法。边界：下游消费者仍需严格的源空间紧致包围盒以及针对全部根的多项式接受树。 |
| SignedSeedFrames / Slabs / CellCover / SourceCover | 对应 G32：构造 signed seed 闭球并完成 48 个混合索引的组合拒绝。边界：仍需保留真 Hadamard 补全接口。 |
| SignedSeedFlatEnergy / FiniteCenters / FiniteSourceCover | 对应 G33：建立平坦能量残差平方和分解与 8 个酉符号中心，证明下块 Frobenius 误差半径约 0.776。边界：非全源空间排除定理。 |
| SignedSeedGridFreePolar / SharpRounding / GridFreeCenters / [SignedSeedGridFreeFullMatrix](SignedSeedGridFreeFullMatrix.lean) / [SignedSeedCenterFourier](SignedSeedCenterFourier.lean) | 对应 G34 与 G35：G34 证明连续 polar 比较下块误差 $< 1/16$ 与小残差 $1/5$ 系数舍入；G35 紧化下块误差界至 $< 161/1024$，证明完整 6×6 矩阵 Frobenius 距离满足 $\|H - \text{fullCenter}(b)\|_F < 1/6$、主值循环相位范数 $< 1/36 < 3/100$，证明 8 个复 Hadamard 中心构成六次单位根 Fourier 矩阵在行列置换下的单一轨道，并证明实际源矩阵的 6 个归一化列向量直接落入半径 $1/36 < 3/100 < 1/10$ 的 Stage C 循环相位球 `MUB6Global.InBall`（`actual_source_columns_in_cycle_ball`）。 |

各项依赖成果已严格绑定对应来源文献，分别参见 [2012 McNulty–Weigert](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)、[2026 Sun](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/MutuallyUnbiasedBasesCommonStatesCompletionAndExtensionObstructions2026/README.md) 与 [2026 OpenAI](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/TheMaximumNumberOfMutuallyUnbiasedBasesInDimensionSix2026/README.md)。需要说明的是，Sun 文献中的有限图数据与 48 域中心并不自动认证全部候选态的覆盖完备性；OpenAI 路线的 Global* 结论依赖于单一共享源（ONE source）、两两不相交的 6-clique 结构与 36 条跨 U 边，这与 Sun 的“无第三基”（no-third）路线存在本质区别。严禁从 `Papers` 目录向 `OpenQuestions`、`Tests` 或研究包进行反向依赖导入。

辅助性算法库复用遵循严格边界：2019 年 [Frobenius core](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/SamplingBasedSublinearLowRankMatrixArithmeticFrameworkForDequantizingQuantumMachineLearning2019/EvenSVTFrobeniusCore.lean) 仅作为既有证明的轻量封装（wrapper）公开；2017 年 [Taylor 辅助定理](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/QuantumLinearDifferentialEquations2017/Theorem5V2Aux2.lean) 则直接复用已有的半平面界。两项工作均具备独立的正式论文身份，不得混淆为 MUB 的文献依据；新增的 MUB 桥接定理亦不扩大原有算法的覆盖范围。

严格回归测试由 [verification/Tests](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md) 统一管理，覆盖两套原始消费者、全量 binder 绑定、非实数/边界/零半径等真实测试用例，以及针对新模型的同 cell 组合回归。历史验证仅对对应提交有效，当前代码组合必须全量重新验证，不得依赖本地私有的 `MUB6Research` 依赖图。

论文统一身份（`qa_`）与 coverage 的具体缺口见对应研究包。严禁将源码层面的简单符号拼接、局部编译成功、公理白名单打印或有限网格数据接受混淆为数学定理 $\neg\text{FourBasesExist}$ 或 $N(6)=3$；亦不得为了规避元数据检查而剥离具备明确文献来源的成果。已有成果均依照 [吸收清单](../../../OPEN-QUESTIONS/mub6/absorption.md) 追踪记录；其实际准入、当前版本回归及分支合并由 PR 独立核算，不得提前宣称已合入 main 分支。其中，G32/G33 的通用类型由 `Tests.MUB6AbsorptionRegression` 约束，G35 全矩阵半径与 Fourier 置换轨道、Stage-A 20×13 Jacobian 排除证书以及同输入排除／覆盖桥分别由 `Tests.MUB6SignedSeedFullMatrixRegression`、`Tests.MUB6StageAConcreteJacobianRegression` 与 `Tests.MUB6ExclusionCoverageBridgeRegression` 严格绑定。
