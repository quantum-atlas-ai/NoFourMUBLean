# MUB6 阶段归并

## 采用范围

- 来源为 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的固定 head `76ffd0d27f950335547f86872bbec1519ba8a6a8`。完整原始 Lean 发布物、原始证书输入和已实际运行的最大元消费者保存在[原件目录](sources/no-four-mubs/README.md)。
- OQ 的 [完整基最大元等价](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompleteAtlasMaximum.lean)把原题的最大元与四组酉矩阵不存在精确等同，并复用显式三基下界。旧 OpenAI 路线的 [九坐标盒覆盖判据](../../QatlibOpenQuestions/Papers/MUB6SeedRerun26/BoxDistance.lean)来自 MIT 发布的独立重跑；已抽取为公开依赖闭包。
- 原版全域消费者和空 record 最大元消费者分别用官方 `leanchecker --fresh` 重放，均退出 0，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。[全域回执](sources/no-four-mubs/native-global-verification.json) · [最大元回执](sources/no-four-mubs/native-recordfree-fresh-retry-verification.json)
- 源档的两个工具链入口均经过解包检查。原锁的完整基模型源文件与已实际验证的输入逐字节一致。
- [#1787](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1787) 固定于 `8eb819aa443b0064410a44f4573d2e4bfca78a7b`，提供编号 0 在原发布半径上的中心误差认证、有理二次预测、严格相位预算与条件性解析延拓。源码进入 [SeedZeroEnvelope](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedZeroEnvelope.lean)，[严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedZeroEnvelopeRegression.lean)使用 4、21、30、36 维的原模型维数并审计五个声明。该模块的常量和结论绑定本题固定种子。
- [数学推导](notes/atlas-field-pilot-20261201.md)与[有理重放](experiments/seed0-envelope/check.py)保留完整来源。从 `fe84a3b70425fbcff5e52293945d2446823a1e54` 解包只读数据，并用固定上游 `wholeball_basis.json` 重算。输出与[归档证书](experiments/seed0-envelope/certificate.json)逐字节相同，SHA-256 为 `6af9d422fec4971d8ac76873c2a8b98a11be7390721b77cafec5acab0ce8c66a`。

## 残余与恢复入口

- 显式三基给出下界。全域上界仍需给出全部真实种子与边界球的覆盖、转移、Fourier 锚点，以及独立 Tao 排除。各路线所依赖的原始输入、局部核验和迁移诊断继续从 [#1766 固定数学快照](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/proof-plan.md)恢复。
- 独立复评 [#1798](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1798)确认 #1787 的阶段成果。要把编号 0 的实际两侧签名、张量界与原相位预算连接到 `SeedBallCert.hC1`，仍需在 Lean 4.35 上完成同一个实例，再接同球的 Stage C。这个接合是继续投入的首个检验。

九维种子盒的接收入口为 [Dev #1660](https://github.com/quantum-atlas-ai/qatlib-dev/pull/1660)。完整基最大元等价由该题工作区维护，后续全域证书继续从 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 接续。

## Fourier 图在原点的阶段归并

本次固定 [#1766 的研究 head](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f)，吸收 Fourier 图在零参数处的几何、精确有理数据，以及实际边球半径与论文排除半径的接合判据。

- [原点几何](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOrigin.lean)证明实际 31 个实方程在 Fourier 矩阵上成立，给出矩阵块补全和 affine 重排。对原 22 维投影方程，已经给定的球内唯一根只能是零。
- [有理数据](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOriginData.lean)检验 31 项精确零值及两个七维盒的原点包含。原输入、重放入口与逐文件核验摘要见[固定实验](experiments/fourier-anchor/README.md)。
- [半径适配](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAtlasRadius.lean)将已供给的半径 `7/40` 排除谓词传递至实际二进制有理边半径，同时核对相位约定与零绕数。[核验回执](notes/fourier-edge-radius.json)

这批的原点结论仍以所给投影方程的唯一性为前提，半径适配仍以所给排除谓词为前提。全域上界另需实际全球语义见证与其余连续排除。当前归并通过同名严格消费者核查组合。

## 种子中心、球面覆盖与有限标签

以下声明和消费者来自 [#1766 固定提交](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f)。

- [发布侧签名](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPublishedSideRoot.lean)把实际非奇异侧签名写成由三项 Gram 数据决定的二次方程的根，并证明判别式等于四倍签名虚部的平方。[种子 0 中心检查](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterPilot.lean)对水平与垂直两侧检查六个残差和六个 Jacobian 行界；通过球内收缩判据得到满足指定区间前提时的唯一零点。
- [四个种子的帽](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapBounds.lean)证明编号 2747、2762、2763、2772 的实际有理帽覆盖任意正半径的整个边界球面。编号 [1892](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapPilot.lean) 用八个坐标面上的递归分割树证明覆盖，编号 [2764](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPolarPilot.lean) 用有理极点枚举证明覆盖。
- [种子 0 整球数值条件](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasWholeBallScalarData.lean)核查原半径和收缩率、误差、预算之间的有理界。[预测导数](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPredictorJets.lean)与[余项判据](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPredictorRemainder.lean)验证二次相位路径上六项复指数和的逐阶导数，以及带供给导数界的 Taylor 余项。
- [Tao 有限图](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoOrthogonalityGraph.lean)核查 155 个标签、70 条边和三色，并推出每个团至多有三个顶点。[标签半径](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoLabelRadius.lean)核查每个标签在周期坐标中的半径小于十分之一。把任意连续配置投影到这些标签仍需单独的分格与交叉约束证书。

## Tao 矩阵中心的有理 Gram 下界

[#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f/QatlibOpenQuestions/OpenQuestions/MUB6/AtlasTaoGram.lean) 将 Tao 三次单位根矩阵在 15 个无序行对上的相位方程系数写成整数矩阵。设 `G` 为两倍实 Gram 矩阵、`P` 为行和列均为零的方向上的正交投影，则源码验证整数剩余矩阵 `R = 4G - 36P` 满足 `RᵀR = 60R`。由此得到每个实零行和、零列和方向的二次型下界 `xᵀGx ≥ 9‖x‖²`。 [指数表](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoMatrixExponents.lean) · [定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasTaoGram.lean) · [严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6AtlasTaoGramRegression.lean)

该下界在给定 Tao 矩阵中心计算。把中心的线性数据变成邻域或全域排除仍需独立的覆盖及非线性证书。
