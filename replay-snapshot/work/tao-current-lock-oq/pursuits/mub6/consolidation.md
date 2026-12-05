# MUB6 阶段归并

## 采用范围

- 来源为 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的固定 head `76ffd0d27f950335547f86872bbec1519ba8a6a8`。完整原始 Lean 发布物、原始证书输入和已实际运行的最大元消费者保存在[原件目录](sources/no-four-mubs/README.md)。
- OQ 的 [完整基最大元等价](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompleteAtlasMaximum.lean)把原题的最大元与四组酉矩阵不存在精确等同，并复用显式三基下界。旧 OpenAI 路线的 [九坐标盒覆盖判据](../../QatlibOpenQuestions/Papers/MUB6SeedRerun26/BoxDistance.lean)来自 MIT 发布的独立重跑；已抽取为公开依赖闭包。
- 原版全域消费者和空 record 最大元消费者分别用官方 `leanchecker --fresh` 重放，均退出 0，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。[全域回执](sources/no-four-mubs/native-global-verification.json) · [最大元回执](sources/no-four-mubs/native-recordfree-fresh-retry-verification.json)
- 源档的两个工具链入口均经过解包检查。原锁的完整基模型源文件与已实际验证的输入逐字节一致。
- [#1787](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1787) 固定于 `8eb819aa443b0064410a44f4573d2e4bfca78a7b`，提供编号 0 在原发布半径上的中心误差认证、有理二次预测、严格相位预算与条件性解析延拓。源码进入 [SeedZeroEnvelope](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedZeroEnvelope.lean)，[严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedZeroEnvelopeRegression.lean)使用 4、21、30、36 维的原模型维数并审计五个声明。该模块的常量和结论绑定本题固定种子。
- [数学推导](notes/atlas-field-pilot-20261201.md)与[有理重放](experiments/seed0-envelope/check.py)保留完整来源。从 `fe84a3b70425fbcff5e52293945d2446823a1e54` 解包只读数据，并用固定上游 `wholeball_basis.json` 重算。输出与[归档证书](experiments/seed0-envelope/certificate.json)逐字节相同，SHA-256 为 `6af9d422fec4971d8ac76873c2a8b98a11be7390721b77cafec5acab0ce8c66a`。

## 全部种子坐标框架的有限复核

保留 [2,775 个实际坐标框架的原 Lean 证书和复现程序](formalization/README.md)，以及对全部种子 19,425 个切向 Gram 间隙的整数核对。切向结论的 Lean 已验分片覆盖首十二个种子的 84 个不等式。

## 第 0 个种子的实际局部 Hadamard 族

[#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 的[实相位构造](../../QatlibOpenQuestions/OpenQuestions/MUB6/PublishedFlat/Physical.lean)在发布的水平与垂直中心球内取两边的实际根。两条分支在原中心解析，存在一个共同邻域，使每个完成矩阵的元素模长均为 1，且满足 `H * Hᴴ = 6 I`。证明用[两项多项式电路](../../QatlibOpenQuestions/OpenQuestions/MUB6/PublishedFlat/Circuit.lean)核验强制块的平坦性。

[物理参数定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/PublishedFlat/SourceGerm.lean)将该族接回原始实参数，证明在参数零点连续，并在零点邻域保留逐元素模长与 Gram 条件。严格消费者审计多项式电路、指定中心、实际局部族与物理参数定理的公理依赖。[局部族消费者](../../verification/QatlibOpenQuestionsTests/MUB6PublishedFlatGermRegression.lean) · [物理参数消费者](../../verification/QatlibOpenQuestionsTests/MUB6PublishedFlatSourceRegression.lean)

把局部族用于发布者规定的完整种子球，仍需给出该半径上的解析与相位余项界，并接到种子覆盖和阶段 C。

## 实际中心 Gram 及导数证书

从 [#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 采用种子 0 的[中心 Gram 消费者](../../verification/QatlibOpenQuestionsTests/MUB6ExactPhysicalGramRegression.lean)，其结论由实际水平、垂直中心根给出物理矩阵正规 Jacobian 的左逆。相同来源的[实际行导数](../../verification/QatlibOpenQuestionsTests/MUB6DirectDerivativeRegression.lean)、[二次剩余两套坐标架](../../verification/QatlibOpenQuestionsTests/MUB6QuadraticResidualFramesRegression.lean)和[带符号封闭区间](../../verification/QatlibOpenQuestionsTests/MUB6SignedEnclosureRegression.lean)保留原完整定理和公理审计。

此批采用具体原中心与对应坐标架的定理。将带符号余项应用到发布者指定的整个种子球上仍需给定该球上的估计。

## 残余与恢复入口

- 显式三基给出下界。全域上界仍需给出全部真实种子与边界球的覆盖、转移、Fourier 锚点，以及独立 Tao 排除。各路线所依赖的原始输入、局部核验和迁移诊断继续从 [#1766 固定数学快照](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/proof-plan.md)恢复。
- 独立复评 [#1798](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1798)确认 #1787 的阶段成果。要把编号 0 的实际两侧签名、张量界与原相位预算连接到 `SeedBallCert.hC1`，仍需在 Lean 4.35 上完成同一个实例，再接同球的 Stage C。这个接合是继续投入的首个检验。

九维种子盒的接收入口为 [Dev #1660](https://github.com/quantum-atlas-ai/qatlib-dev/pull/1660)。完整基最大元等价由该题工作区维护，后续全域证书继续从 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 接续。

## 第 0 个种子的 Stage C 有限排除

[#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 的 [Stage C 图定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCSeed0Graph.lean)采用实际 741 个标签的正交与无偏邻接表。每个顶点的无偏邻域都含在至多五个正交独立集的并中，因此其中找不到六个两两正交的标签。[严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6StageCSeed0GraphRegression.lean)以 `Fin 3 ⊕ Fin 3` 为两组的索引，核验两组六团排除及允许公理。

使用[固定几何输入](notes/seed0-stagec-geometry.json.gz)与[原提取程序](experiments/export_stagec_seed0_graph.py)重算全部 741 个邻域与 384 个独立集模板。生成 Lean 文件与[固定邻接数据](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCSeed0GraphData.lean)逐字节一致，SHA-256 为 `b3ad151be76e785f0a08d41d800eb2507c91f0bb0e61c3c1fe7f4db12b327d90`。[原推导和连续证明接口](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f/pursuits/mub6/notes/seed0-stagec-no-two-cliques.md)

要将该有限排除用于实际种子球，仍须将连续向量送入同一组标签，并证明真实的正交和互无偏关系分别映到这份邻接表。

## 第 0 个种子的整个发布椭球

原 [严格判别式消费者](../../verification/QatlibOpenQuestionsTests/MUB6FirstFullEllipsoidStrictRegression.lean) 直接应用主线已采用的仿射相位、严格多项式与全椭球定理，对原半径中的任意实际四维参数核验严格性。256 个仿射格的原有理下界已重算，结果与归档逐字节相符。[原有理回执](notes/seed0-affine-strictness-cells.json) · [重算程序](experiments/check_seed0_affine_strictness.py)

[全域符号消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedZeroFullSignsRegression.lean) 使用同一整椭球。结论沿用原定理对匹配矩阵和已给连续分支的前提，原半径上的统一存在性由后续源证书承接。

## 第 0 个种子的支持图与实际着色

从 [#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 采用 741 个实际相位标签的支持图与四轮着色。整数重算得到 42,388 条候选正交边、136,848 条候选无偏边和 1,583 个独立位掩码。四轮支持域分别含 741、231、118 和 44 个标签。[重算程序](experiments/seed0_support_graph.py) 生成的图数据、总检查和各分片与采用版逐字节一致。

[具名回执](notes/seed0-raw-coloring-named-18847.json) 固定 [独立构建 #18847](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18847) 的 109 项 Lean 闭包。六个目标均通过，其中 [严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6Seed0PhysicalColoringRegression.lean) 在给定全部物理行证书、实际标签归属及两组内部正交时，排除两组六向量间的完全互无偏。实际物理行证书继续按原序分批接入。

## 第 0 个种子的实际物理行

[八批具名模块及前驱摘要](notes/seed0-pair-rows-named-prefix-18891.json) 固定原序 `[0,354)` 的 62,481 个不同标签对，记录其在实际相位球中的双向物理证明。90 个新 Lean 文件保留原始分片与八个批次入口，均由 [整数行生成器](experiments/seed0_pair_batches.py) 重算为相同字节。采用树的 112 份项目 Lean 闭包与固定来源相同。[接续构建 #18891](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18891)

实际连续覆盖仍需证明 `[354,741)` 行，并给出任意物理输入总能进入这些实际标签的全域条件。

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

## 实际种子中心的极端样本

[选择记录](notes/phase-atlas-center-extremes/selection.json)固定 2,775 个原中心中水平和垂直绝对角量的四个极值。已从四份固定输入重新生成编号 0442、2132、2479、2547 的八侧 Lean 证书，生成文件与原归档逐字节一致。严格消费者量化原六维相位中心闭球内的唯一零点和所选侧的符号区间。种子 0 的两个有向根和无方向的中心唯一性也有各自的严格消费者。全种子按原数据的存在性依然是剩余范围。 [极端样本消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasExtremeCentersRegression.lean) · [记录生成器](experiments/export_atlas_center_records.py)

## Tao 矩阵中心的有理 Gram 下界

[#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f/QatlibOpenQuestions/OpenQuestions/MUB6/AtlasTaoGram.lean) 将 Tao 三次单位根矩阵在 15 个无序行对上的相位方程系数写成整数矩阵。设 `G` 为两倍实 Gram 矩阵、`P` 为行和列均为零的方向上的正交投影，则源码验证整数剩余矩阵 `R = 4G - 36P` 满足 `RᵀR = 60R`。由此得到每个实零行和、零列和方向的二次型下界 `xᵀGx ≥ 9‖x‖²`。 [指数表](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoMatrixExponents.lean) · [定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasTaoGram.lean) · [严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6AtlasTaoGramRegression.lean)

该下界在给定 Tao 矩阵中心计算。把中心的线性数据变成邻域或全域排除仍需独立的覆盖及非线性证书。

## 种子球边界转移与角点预测

[固定来源 #1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 将源种子球的帽写在齐次坐标中。[仿射转移](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransfer.lean) 用有理 Gram 恒等式与非负乘子证明帽上每一点严格落在目标球内。[非零绕数转移](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransferWinding.lean) 用两个有理端点夹住 π，验证 seed 1127、cap 5 的全部中间值。[证书分片](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransferShards.lean) 给出证书的组合和从局部坐标到物理坐标的对应。

[精确有理重放](experiments/atlas_affine_transfers.py) 从已归档的[压缩输入](sources/no-four-mubs/seed_atlas_certificate.json.gz)核对了 13,432 条零绕数 T0 与 87 条非零绕数 T0 的两个端点。压缩输入的 SHA-256 为 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。[T0 严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6AtlasAffineTransferRegression.lean)消费 seed 0 的实帽结论，并核验非零绕数的精确证据。

[首个 T1 与 T3 角点的预测](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasFirstCornerPredictors.lean) 给出三组实际有理一次项的 Gram 证书和两项签名预测。定理以指定的点态余项预算为前提，覆盖四维目标种子坐标、四维边图参数、36 维相位距离和两项有符号边界。[角点严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6AtlasFirstCornerPredictorsRegression.lean)审计各项证书与结论；[重放程序](experiments/replay_first_corner_transfers.py)保留固定上游版本及再生成入口。

使用上游提交 `827b48379bf52fc0272654afe54f682f7eb77036` 和 224 位 Arb 重新生成上述角点证书，核对了 T1 的 `0:8 → 501`（群元素 19）、T3 的 `2346:0 → 0`（群元素 44）与边图 0 的完整 C1e 区间检验。生成的 Lean 文件与固定源逐字节一致，SHA-256 为 `ff854e6cc0f6c3ffb27987b097d4404dce68266da527e4a0d789dd642cef91b0`。重放的 JSON 也与固定源逐字节一致，SHA-256 为 `b9adb3e30640c0b518127d99f0203d278e981c8c063e50fbe0eb03d23a721342`。[两项角点的原始推导](notes/first-corner-transfers-20261201.md) · [固定输入与复验结果](notes/first-corner-transfers-20261201.json)

这一阶段保留了角点与球面证书的实际量词。把三组点态余项前提接到真实非线性完成、构建其余全部语义转移并完成全域排除，仍属于原 PR 的剩余证明。

## Tao 整数筛、终格和宽阈值图

从 [#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 采用 Tao 整数筛的层间组合、末格索引和宽阈值有限图。[整数筛消费者](../../verification/QatlibOpenQuestionsTests/MUB6TaoCanonicalSieveRegression.lean)在完整的 12、24、48、96 层物理分类前提下排除六个两两正交的无偏列。[首层消费者](../../verification/QatlibOpenQuestionsTests/MUB6TaoM12OriginalRegression.lean)检验原序前 1,024 项幸存父格的物理分类。[宽阈值图消费者](../../verification/QatlibOpenQuestionsTests/MUB6TaoWideGraphRegression.lean)核查实际整数内积与阈值的正反例，并排除 155 个标签中的六元阈值团。

这些结果固定原网格和标签。全域 Tao 排除仍需供给上述四层的完整分类实例。

## Tao 筛 12 等分层的原格全域有限分类

从 [#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 采用 [`all_originals`](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12AllOriginals.lean) 及八段原格证明。定理量化全部 248,832 个编号。对每个父格在 6 等分层幸存的编号，给出原保留表中的下标，或相应删盒模板、源列、置换、共轭位及绕数的精确匹配见证。

[独立构建 #18656](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18656) 以 Lean 4.35.0 和固定依赖构建运输模块、八段和汇合模块，十项目标退出码均为零。与本批对照，受测的完整项目导入闭包、工具链、依赖锁和 [17 份输入摘要](notes/tao-m12-named-kernels-18656.json) 相同。当前 Lake 配置额外关闭全量构件恢复。用[固定原始数据](notes/tao-m12-original-transport.bin.gz)与[原生成器](experiments/tao-clique/export_m12_transport_lean.py)重算的数据模块、八段源码及[分段清单](notes/tao-m12-full-source-manifest.json)均逐字节一致。

把整数匹配推出整层连续闭盒排除，需要实际物理模板及对应的连续定理。

## Tao 筛 12 等分层的连续闭盒分类

[原整层定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12FullPhysical.lean)用已验证的八段原格分类和实际 747 个物理模板，把有限匹配转换为原闭盒上的连续删盒。对每个父格幸存的原编号，定理给出原表的保留下标，或一个实际 Tao 列在整个原闭盒上的排除结论。[严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6TaoM12PhysicalRegression.lean)把完整声明赋给 Tao 筛的 `PhysicalTwelve` 前提，并审计公理白名单。后续三层各需自己的完整物理分类。

## Tao 筛的细化证书与 24 等分原序前缀

采用 [#1766 固定源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f) 的 [三层原序见证与重放程序](notes/tao-original-refinements/README.md)。24、48、96 等分层的 1,572,480 个原序候选均已重算，1,541,310 次删除逐项核对五个整数方程。三个压缩文件及记录清单与固定版本逐字节一致。

[具名模块的哈希链回执](notes/tao-original-refinements/named-prefix-m24-18893.json) 将 24 等分层的已通过内核范围推进至原序 `[0,196608)`，并记录前 2,304 个物理模板适配。两类范围各按原定理的量词保留。全格连续覆盖仍需要完成剩余原序分片及三层组合。 [接续构建 #18893](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18893)
