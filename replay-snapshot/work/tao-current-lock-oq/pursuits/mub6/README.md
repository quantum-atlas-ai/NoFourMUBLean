# MUB6：原始四基问题与证明缺口

本问题的核心主研究单元为 `S4-OPEN-MUB6`。其余有关坐标表示、局部排除与证书构造的单元均作为支撑性工作，各自保留原有的依赖关系与验收标准；不可将支撑性进展简单合并或等同于主问题的整体解决。

- 正式目标定义：[Dev S4-OPEN-MUB6](https://git.chenzhaoyun.com/qatlas-lean-lib/src/branch/main/GOALS/units/S4-OPEN-MUB6.json)。
- 支撑单元定位：严格保留上述关于表示、局部排除与证书的限定边界。具体的数学转换与条件性用途参见[唯一详细状态](proof-plan.md)以及[正式 API](../../QatlibOpenQuestions/OpenQuestions/MUB6/README.md)；当前入口不对这些支撑单元的 ID 进行逐项枚举，亦不从规划图补造已消费清单。

## 当前研究

[接手 prompt 与 2026-12-03 源码快照](HANDOVER.md)

[当前研究 PR #2054](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/2054) 在更新后的 Qatlib 锁上接续已关闭的 [#1946](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)，沿用 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的原命题与研究历史。主线已采用 [2,775 个坐标框架与切向证书](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1943)、[四个极端中心的八侧根](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1944)、[首球 256 格的严格性与符号判据](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1945) 和 [Tao 的 12 等分层连续分类](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1933)。Tao 的 24 等分层及首球的 741 行标签图已有完整回执。Tao 后续各层与首球整树的核验进度见[交接](HANDOVER.md)。

首球的新核验从真实相位的三阶导数出发。逐列求导给出 $z(-3uh-iu^3)$，其中 $u$、$h$ 是沿同一方向的一、二阶相位导数。[Lean 的实部与虚部恒等式](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCubicRow.lean)已在 4.35 内核通过。独立脚本逐一比较 256 个整数方向的 21 个投影坐标，重算全部 5,376 项；两式在每个变量上的次数至多为三，四点逐坐标插值足以确定多项式。可在仓根运行 `python3 -B pursuits/mub6/experiments/check_first_cubic_identity.py .`。[整数复算源码](experiments/check_first_cubic_identity.py)

原版 Lean、完整证书输入及两份空内核重放回执已通过 [#1807](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1807) 纳入主线。当前研究继续按[阶段归并记录](consolidation.md)所载未完成的全域证书和具名构建范围组织。

2026-12-01 恢复全域核验证明。现有证明的固定源码、证书输入、独立重放方法及尚待填入的 Lean 字段，集中在[全域证书重构](proof-plan.md#kernel-atlas)。既有的精确三基和完整正交基模型继续作为最大数结论的下界及消费者。[研究 PR #1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766)

编号 0 的原椭球相位包络补充了中心相位证书、有理二次预测和正规解的解析延拓。实际两侧签名与 `SeedBallCert.hC1` 的完整接合仍待验证。[数学推导](notes/atlas-field-pilot-20261201.md) · [来源 PR #1787](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1787)

2026-11-15 来源更新：已核准外部 NoFourMUBS 的完整数学证明与严格计算证书覆盖任意四基排除，固定论文、源码、实际定理及证书回执见[原题卡的最新来源核对](../../questions/mub6.md#external-resolution-20261115)。本工作区沿原身份继续核验与重构；外部的 Lean 全域定理仍以 atlas 证书为显式参数，具体数值实例由 Lean 外的 Arb/Julia 检查。本仓尚未完成全域证书接入与全部重放，下文的局部成果和形式化缺口均指本仓现状，不表示全球尚无完整数学解答；原合同、独立评价及验收边界继续保留。

原问题的核心目标依然是判定：六维复空间中是否存在任意四组正交归一基（ONB），使其满足全部六对相互无偏约束。当前已有形式化成果涵盖精确三基构造、无损 132 实坐标归约、固定实例的局部排除、可靠的条件性覆盖检查器，以及真实四基去相位、seed 提取、$\mathrm{U}(2)$ 参数化单元/Taylor 展开、框架极分解与 comparison 几何结构。**必须明确：本仓目前尚未建立关于任意四基不存在性的无条件定理，未获得已经验收的全域证书，亦未对 OpenAI 原稿中的全局数值计算完成独立认证。**

最新形式化进展包含三项关键成果：

其一，[G35 全矩阵半径与循环相位桥](routes/grid-free-full-matrix-draft.md)（对应 [`SignedSeedGridFreeFullMatrix`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedGridFreeFullMatrix.lean) 与 [`SignedSeedCenterFourier`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedCenterFourier.lean)）将 signed seed 闭球 $\sum s_k^2 \le (1/32)^2$ 上的局部覆盖从 G34 的下块距离 $< 1/4$ 推进至完整 $6\times 6$ 矩阵 Frobenius 距离 $< 1/6$ 与循环相位 $\ell_2$ 范数 $< 1/36 < 3/100$；建立了 8 个复 Hadamard 中心基于六次单位根 Fourier 矩阵的单一置换轨道，并严格证明实际源矩阵的归一化列向量全部落入半径 $1/36 < 3/100 < 1/10$ 的 Stage C 循环相位球 `MUB6Global.InBall`（`actual_source_columns_in_cycle_ball`）。

其二，[`StageAConcreteJacobian`](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageAConcreteJacobian.lean) 显式构造了 $20\times 13$ 实 Stage-A Jacobian 矩阵，严格证明了一般 4 模共享 seed 方程的对偶抵消恒等式 `stageAJacobian_four_row_cancellation`、任意非消失 seed 中心 `(a, b, c)` 与比较中心 $D$ 下的 4 模 9 列对偶抵消定理 `generalFourModeStageAJacobian_vecMul_seed`、线性支持归约恒等式 `generalFourModeStageAJacobian_linearSupport_eq`、`Jtheta = 0` 下线性支持恒零定理 `generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero`、余项支持 $\ell_1$ 上界 `generalFourModeStageAJacobian_remainderSupport_le_l1`、常数缺陷归约恒等式 `generalFourModeStageAJacobian_constantDefect_eq`，以及一般中心 4 模单元排除归约定理 `general_four_mode_stage_a_cell_excluded_of_uncoupled`。在此基础上，分别确立了针对一般单位 seed 中心的 4 行共享 seed 线性界 `general_stageASeedLinear_sq_le`（$\le (R_s^2 / 2)^2$）、一般中心 4 模一阶扰动二次能量界 `sum_normSq_generalFourModeJSeed_perturbation_le`（$\le 64(\sum_r w_r^2)(R_s^2 / 2)^2$）、加权 $(9/8, 9)$ 二次 Taylor 余项能量包络 `general_four_mode_zero_jtheta_remainder_le` 与 `general_four_mode_theta_zero_remainder_le`（$\le \frac{9}{8}z_2 + 9 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2$）、一阶扰动分解引理 `stageALinearPerturbation_eq_add_zero_Jtheta`、三项无平方根加权 $(9/8, 18, 18)$ Young 不等式 `normSq_sub_add_le_weighted_eight`、4 项复 Cauchy–Schwarz 不等式 `normSq_sum_fin4_le` 与盒半宽 $h$ 下角度方向能量界 `sum_normSq_theta_Jtheta_le`（$\le 4 h^2 \|J_\theta\|_F^2$）、任意非零 `(Jtheta, theta)` 下的完整加权二次余项包络 `general_four_mode_full_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 18 z_{\theta,2}$）与仅依赖 $h$ 及 $\|J_\theta\|_F^2$ 的盒式余项包络 `general_four_mode_box_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 72 h^2 J_{\mathrm{Frob},2}$）、消去抽象余项假设 `hRem` 的自包含一般中心 4 模排除定理 `general_four_mode_zero_jtheta_cell_excluded`、`general_four_mode_theta_zero_cell_excluded`、`general_four_mode_full_cell_excluded` 与 `general_four_mode_box_cell_excluded`，以及任意精确单位 seed 中心上的常数消失定理 `stageASeedConstant_zero_of_exact_center`、一般中心双 Gram 块共享 seed 恒等式 `shared_seed_equations_of_general_seed_blocks` 与从实际 $6\times 6$ 复 Hadamard 源直接排除 Stage-A 单元的定理 `general_four_mode_actual_source_zero_jtheta_cell_excluded`、`general_four_mode_actual_source_theta_zero_cell_excluded`、`general_four_mode_actual_source_full_cell_excluded` 与 `general_four_mode_actual_source_box_cell_excluded`。该模块同时在 signed seed 处严格证明其在全部 48/64 拒绝混合角切片（`SignedSeed.rejectMixing j = true`）的正宽度单元上分别具备无耦合下的 $37/768 > 0$、单模 `--` 耦合下的 $583/12288 > 0$、双模同时耦合下的 $287/6144 > 0$ 以及一般参数化 4 模（$\sum_r |w_r| \le 6$，含全 4 模具体实例 `signedSeedFullFourModeRowWeights = ![3/2, 3/2, 3/2, 3/2]`）下的 $139/3072 > 0$ 严格一致有理排除余量（`signed_seed_four_mode_rejected_cell_stage_a_excluded`、`signed_seed_full_four_mode_rejected_cell_stage_a_excluded`），将 `general_four_mode_actual_source_box_cell_excluded` 在 signed seed 精确单位中心 `(-1, SignedSeed.signs, SignedSeed.signs)` 上具体化（有理余项预算 $7857/524288 \le (1/8)^2$，`signedSeed_box_zero_jtheta_remainder_sq_le`、`signed_seed_actual_source_four_mode_box_cell_excluded`），并建立了直接消费上述各级 Jacobian 与一般盒式排除证书的端到端源覆盖定理 `actual_source_surviving_cells_via_four_mode_stage_a_jacobian`、`actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian`、`actual_source_surviving_cells_via_general_box_stage_a_jacobian` 与 `actual_source_surviving_cells_via_general_box_full_four_mode_stage_a_jacobian`。

其三，[`MUB6ExclusionCoverageBridge`](../../QatlibOpenQuestions/OpenQuestions/MUB6/MUB6ExclusionCoverageBridge.lean) 正式打通了 `BasisMUBFamily` 去相位覆盖链与 `MUB6Root`/`MUB6Global` 排除端点的同输入桥接。利用量子态与循环相位的置换等变性，将全部 8 个 signed seed 中心的 Stage C 排除消费者与归一化列相位球严格归约为单一六次单位根 Fourier 标准中心 `SignedSeed.canonicalCenter`；构造解析中心球兼容图 `ballPairOrthogonalGraph` 与 `ballPairUnbiasedGraph` 并彻底消去抽象保边前提 `hO`/`hU`（`no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs`）；完成全部 8 个酉中心 6 个列相位球在半径 $1/36$ 下的 $6\times 6$ 兼容图完整分类（`ballPairOrthogonalGraph_fullCenterColumnPhase_iff`、`not_twoSixPattern_fullCenterColumnPhase`）；证明候选态至中心球重叠传输定理 `fullCenter_perturbedCandidate_inBall_center_overlap_bound`、`fullCenter_column_ball_candidate_center_overlap_bound`，以及四基闭球端到端双向列-候选球中心重叠约束 `four_basis_signed_seed_canonical_column_candidate_overlap_bound`。同时，定义了标准中心与全部 8 个酉中心列对候选球的解析 $U$-兼容谓词 `canonicalColumnCandidateUCompatible`、`fullCenterColumnCandidateUCompatible`，以及 Frobenius 兼容谓词 `canonicalFrobeniusCandidateCompatible`、`fullCenterFrobeniusCandidateCompatible`（在 $r_H = 1/6$ 下严格强于半径 $1/36$ 的 $U$-兼容谓词，`frobenius_one_div_six_lt_column_ball_one_div_36`、`fullCenterFrobeniusCandidateCompatible_imp_uCompatible`）；证明了置换等变等价性 `fullCenterColumnCandidateUCompatible_permutePhase6_iff`、`fullCenterFrobeniusCandidateCompatible_permutePhase6_iff`、解析兼容图与 `TwoSixPattern` 在图同构及八中心剪枝子类型传输下的双向保边与等价性（`ballPairOrthogonalGraph_permutePhase6_iff`、`ballPairUnbiasedGraph_permutePhase6_iff`、`ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`、`twoSixPattern_map_of_imp`、`twoSixPattern_equiv_iff`、`twoSixPattern_fullCenterUCompatibleIndex_iff_canonical`、`twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical`）、列球自排除定理 `not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le`、`not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le`、`fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le`（$s_c \le 1/36$）、四基闭球端到端解析 $U$-兼容与列球不交定理 `four_basis_signed_seed_canonical_column_u_compatible`、`four_basis_signed_seed_fullCenter_column_u_compatible`，并实现了将标准中心与全部 8 个酉中心的候选球覆盖自动剪枝至 $U$-兼容子类型 `CanonicalUCompatibleIndex`、`FullCenterUCompatibleIndex` 及更紧的 Frobenius 兼容子类型 `CanonicalFrobeniusCompatibleIndex`、`FullCenterFrobeniusCompatibleIndex`（含单射嵌入 `canonicalFrobeniusCompatibleIndex_to_uCompatible_injective`、`fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective` 及八中心至标准中心的置换传输双向等价 `fullCenterUCompatibleIndex_equiv_canonical`、`fullCenterFrobeniusCompatibleIndex_equiv_canonical`）的排除消费者 `centerPerturbedCandidate_cover_pruned_uCompatible`、`centerPerturbedCandidate_cover_pruned_frobeniusCompatible`、`fullCenter_perturbedCandidate_cover_pruned_uCompatible`、`fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible`、`no_complete_four_bases_of_fullCenter_pruned_ball_graphs`、`no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs`、`no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs` 与 `no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs`。

需要再次强调：上述定理依然属于局部覆盖、单族正宽度单元排除及同输入桥接结论，不可据此宣称全域四基排除已告完成。

相关数学进展与路线规划请参阅：
- [当前数学快照](proof-plan.md)：追踪最新形式化接口与残余义务。
- [seed/Stage A 路线](routes/openai-stage-a.md)：记述 seed 提取与局部流形展开。
- [G35 全矩阵半径与相位桥](routes/grid-free-full-matrix-draft.md)：无网格八中心覆盖与循环相位界。
- [同输入排除／覆盖桥](routes/exclusion-coverage-same-input-bridge.md)：打通去相位覆盖与图/多项式排除的同输入连接。
- [路线限制](routes/limitations.md)：明确已知瓶颈与有据停止条件。


## 材料入口

[原合同](card.md) · [seed 合同](contracts/pr631.md) · [正式 API](../../QatlibOpenQuestions/OpenQuestions/MUB6/README.md) · [来源](sources/README.md) · [历史附件](attachments/README.md) · [吸收清单](absorption.md)。

- 问题身份与父 unit：`S4-OPEN-MUB6`；稳定问题名称为 `mub6`。
- 题目卡：[六维复空间 MUB](../../questions/mub6.md)。
- **唯一详细当前数学快照**：[proof-plan](proof-plan.md)，按 [GOALS unit 图](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/GOALS.yaml) 组织已证转换、条件性接口和残余。
- 冻结合同：[603 合同与编号说明](card.md)、[631 seed/Stage A 合同](contracts/pr631.md)。`603:Gn` 与 `631:Gn` 是不同编号域，不改公开 FQN 或原终点。
- 主路线：[OpenAI seed/Stage A 几何](routes/openai-stage-a.md)；路线限制及有据停止条件：[limitations](routes/limitations.md)。
- 问题专属 Lean：[MUB6](../../QatlibOpenQuestions/OpenQuestions/MUB6/README.md)，公共入口为 `Qatlib.OpenQuestions.MUB6`。
- 已有下界与固定 T0 排除：[McNulty–Weigert 2012](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/Qatlib/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)。
- 来源：[sources](sources/README.md)；历史科学材料：[attachments](attachments/README.md)；原全局执行格式检查：[audit](audit/README.md)。
- 与 MUB 无关的 C02 草稿：[QSP Newton 初步材料](../qsp-newton/README.md)，不计入 MUB 成果。


已有研究成果已汇总于 [吸收清单](absorption.md)，并统一遵循现行 `qatlas-absorb` 规范进行验收。代码保存至仓库、标记为准备吸收（absorb-ready）、正式合并入库与原题彻底解决是性质完全不同的事实。当前分支的组合成果归入 [PR #603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)；[PR #631](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631) 的原始提交历史、讨论记录、合同约定与来源证据均完整保全，其关闭并不等同于已独立并入 main 分支。各项验证与修正记录均保存在对应 PR 的评审记录中，当前代码组合不可直接继承历史版本的结论；是否达到 `absorb-ready` 以及是否准予合并，一律以当前版本的真实门禁检测与 PR 状态为准。

本目录负责保全任务卡、分阶段合同与自然语言数学推导，但并非动态运行状态数据库。实际提交哈希、执行代理、测试命令、退出码及受测版本均统一记入 PR；文献身份与实际覆盖度（coverage）以 metadata 登记为权威依据。目前三篇相关论文作为用户明确授权的例外，暂时以真实来源及 `qatlas_id_pending` 登记，尚缺少由注册表正式签发的统一身份标识，亦不凭空伪造 `qa_` 标识符；该登记债务与已验收的局部成果明确并存，父单元目前仅能执行部分验收，绝不得凭借辅助性成果宣称主目标已达成。代码权属与验收规范严格遵守 [OpenQuestions 约定](../../QatlibOpenQuestions/README.md) 与 [Lean 统一验证手册](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md#local)。

## 2026-10-24 调研与评价

本轮主 unit 保持 **unassessed**，建议定位为来源核验与可靠证书研究；不因缺完整 Lean 恢复首解高投入。已有两份公开独立搜索及跨库 root 记录检查，旧“等公开执行材料”的理由已过时。

已读 [90607dd 复现报告](https://github.com/maximusrufus/mub6-certified-rerun/blob/90607dd463b097caece56650157386020699d543/AUDIT_REPORT.md)及 issue 6918 完整讨论，并取得 [Jaswal v2 固定原件](https://zenodo.org/records/23533384)。主审和另一独立审阅者分别核读 pp.46–48 的 C.4/C.5，未见转置延拓、最小 gap 选择、重复相位或重排端点缺口；这只认可两条普通数学归约，不是全域排除或程序验收。

下一检验改为 C.6–C.9 到实际 seed/dual-rule 覆盖的连接和有界独立 smoke。本轮未跑完整搜索、smoke 或上游 Lean；跨库 57,480 个 root 通过是来源报告的记录条件核验，不能代替 seed 全覆盖及 B/C 排除重放。详细证据和权限见[本轮来源审阅](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/2290b9ca91256f9b4e3ed009e5cb7e918c018135/docs/assess-20261024-candidates.md#mub-refresh)及[总体安排](../README.md#review-dashboard)。

<a id="frontier-review-20261017"></a>
## 历史调研与评价（2026-10-17）

固定main `52a25038c05b5e6de248ae31eaddb7bb8dd0d36a`；终点评级 **父unassessed；各子unit依GOALS**。已有完整解决主张应降低首次突破预算；缺公开执行材料不证明该主张错误。仅建议真实comparison/Jacobian/可靠余项→一枚正宽度接受单元，检查有效性再扩大覆盖；固定T0、Sun48域及条件StageC不等于所有合法源的全域证书。

本节是[当时全局评价](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#review-dashboard)的单题反馈，依赖关系见[当时的unit依赖表](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#review-unit-dependencies)；两者均为历史记录，不代表当前评价。复用原包现状和固定来源，不宣称本轮重验全部证明；未修改原合同、验收或任务状态，不启动新pursue。

2026-10-25 的新复评已继续核 C.6–C.9 与 dual bound，并原样重放 200/22,829 个 X；不是全域完成。当前证据与下一检验见[评价 PR #53](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/53)；旧记录保留其原日期与执行范围。
