## 研究贡献登记

| 字段 | 内容 |
| --- | --- |
| 问题 | [Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/main/questions/mub6.md)（`mub6`） |
| 贡献范围 | 从 OQ `main` 的 `9c5b2311e1c0e3d298327b9142b8aa32cac4692a` 接续已关闭的 [#1946](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)，把公开 Qatlib 锁对齐至 `93adf0b6c772cbd59b1197a7b3b9135548edb82f`。本分支已同步至 OQ `main` 的 `f39c18bbb4aa5101396121f337023e7a3cb9fe47`。合入差异包含原始 Fourier、首球和 Tao 证书的阶段性 Lean 证明。最终上界仍需在 Lean 内构造完整覆盖、边界转移及局部排除证书。 |
| 材料与验证 | [研究交接和各项源码回执](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/pursue/mub6-fourier-sc175-20261204/pursuits/mub6/HANDOVER.md)、[全局证明计划](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/pursue/mub6-fourier-sc175-20261204/pursuits/mub6/proof-plan.md#kernel-atlas)。已对照目标 `main` 通过静态门禁及 `git diff --check`，并通过 400 项 Python 测试。对照新锁，9,761 份正式 Lean 与严格回归源码的直接 Qatlib 导入路径全部存在。新锁下的完整基等价定理、Fourier 仿射包络和发布 Fourier 边回归目标已通过构建。完整基等价定理与四个原始仿射包络已通过具名传递公理审计，仿射包络的独立源码重验已通过，所得对象与缓存逐字节相同。 |
| 评价入口 | 本 PR 的完整版本未获独立评价。原 PR 及已归并的范围见研究交接。 |

## 本 PR 的累计成果

- 目标是证明六维复空间中两两互无偏的完整正交基最多有三组。Lean 已有三基构造；全局消费者把证书的四基排除转换为完整正交基计数的最大元为 3。
- 原 Fourier 种子 2346、2569、2598、2634 的整域有理数包络已接到同一个真实 SC175 相位代表。四个发布相位窗口已按原半径给出连续分类。SC175 的 97/144 个发布窗口已有整数物理检查，合计 534,312 个原提示词。窗口 (9,10) 的 18,506 个提示词和窗口 (10,1) 的 11,447 个提示词均通过了 Lean 内核。窗口 (1,10)、(4,1)、(7,10) 各有 11,447 个词，均已核对源码和实际导入。新增归档的 20 份分段回执逐片绑定原始检查源码和 Lean 对象，其中 13 片补齐了新的发布坐标。Lean 已核验物理边的交换对称性，因此重放升序标签对即可覆盖两个方向，共需检查 83,436 对。 标签对 (0,297) 的两个发布联合乘子已通过 Lean 和公理审计。全表定理 `edges_checked` 已核验全部 83,436 个升序标签对，并通过三公理审计。17 个合并块的实际导入均已核对。独立解包构建恢复了与原受测版本逐字节相同的 Lean 对象。38 个窗口已有连续覆盖，其中 9 个已在原发布半径下消去算子与半径前提。种子 2346 的两侧原根已在 Lean 中给出全部 36 个复矩阵元素的有理矩形包络，每个实、虚坐标的误差至多 2⁻²⁶。证明通过三公理审计。通用相位升维定理也已通过同一审计，给定矩形和三角函数的有理检查，在原相位分支上给出 2⁻¹⁸ 的水平 Frobenius 误差界。种子 2346 的两侧真实根已接到同一相位分支，具名定理 `center_gauge` 给出上述 Frobenius 界并通过三公理审计。四个原种子的具名 `Actual` 定理已分别在同一个真实相位矩阵上核验冻结法向 Gram 正定、非零行列式和左逆。四个原始中心的 36 项有理矩形及同一存档相位分支上的升维均已核验。2346、2569、2598、2634 的整球连续化定理已通过内核和三公理审计，仍依赖一致 Jacobian、残差、二阶项和切架差四项估计。整球排除及 97 个种子的推广仍待验收。
- `Group00.centers` 已在四个原 Fourier 种子上验证冻结法向 Jacobian 的 Gram 正定、行列式非零及规范左逆，并通过三公理审计。
- `group00_admissible` 已为四个原包络中的 Hadamard 构造真实 SC175 扰动。`group00_windows` 用同一代表完成 (0,0)、(0,1)、(0,2)、(0,8) 的物理相位分类。两条定理的传递公理均通过白名单审计。
- `from_source_gram` 已通过冻结锁的内核和三公理审计。在给定整球上真实相位矩阵的 Gram 恒等式、四个角块字符和严格法向误差时，它给出原参数图所需的 `MatchedChart`。实际四球的逐点输入仍待完成。
- 四个 Group00 种子的切架残差已通过精确有理数回放。复数中心包络内的法向导数矩阵满足左近似逆的 Frobenius 界，给出条件切架误差 2⁻¹⁵，低于整球的 2⁻¹⁰ 预算。有限算术及其接入整球定理的 Lean 验收仍在进行。[原始源表与回放证据](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6b58a9c2fe3b989a44e8789b7d0d1d1efff35ce5/pursuits/mub6/notes/fourier-group00-tangent-residuals.json)
- 原四个种子的二阶校正已重放，沿用完整发布半径和相位误差预算。精确有理数复算在四个种子上均有正余量。沿相位增量展开时最小余量约 1.84×10⁻⁵，沿原参数射线并使用现有五阶余项公式时约 1.68×10⁻⁵。标量检查与矩形内真实导数界的 Lean 验收仍在进行。[系数、逐项界和复验入口](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/2cda7bd242b8b47703bf1525d3dbb4c8c0ac56e6/pursuits/mub6/notes/fourier-group00-quadratic-replay.json)
- 首球的 741 行、274,170 个无序标签对已接到物理图排除。首球 144 个原相位窗口的统一整数定理 `Seed0Native.integer_checks` 已通过内核与三公理审计。真实三阶系数和二阶建议值的残差范数已在当前 Qatlib 锁下从源码重新验证，通过三公理审计。首球终止层 `FirstTerminal.covered` 已通过内核和三公理审计，将 21,277 个原保留格接到原图的 741 个标签。整球消费者继续构建。[源码、对象和真实导入](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/4ff8f81abb40675c66f1c6d85b1a467a8be3197d/pursuits/mub6/notes/seed0-terminal-geometry-verified.json)
- Tao 的 M24 层已经覆盖全部 775,680 个原序候选及 9,611 个物理模板。M48 第 48 批完成，`All48.physical` 将 535,680 个原序候选接成整层物理分类并通过公理审计。该回执使用冻结依赖锁。M96 已核准第 49 至 54 批，连续覆盖前 245,760 个原序候选。第 55 批的末段 15,360 个候选与 `All96.physical` 已通过构建。整个 M96 分类覆盖 261,120 个原序候选和 5,631 个物理模板，已读回核对全部 28 个实际导入。终止层 `Terminal` 仍在构建。[整层源码、公理审计与对象摘要](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/09066adf70533207c88bb17068c25f76cd658cac/pursuits/mub6/notes/tao-original-refinements/m96-complete-physical.json)

## 固定版本及验收边界

- 历史 PR 的最终 head 为 `b065cb13d27e217358bc14fcf86af7a993485ca5`。本分支接回的本地研究提交为 `2948b40d3f7addd5e9afb1d80d65f4f82083664c`。发布数学数据固定为 NoFourMUBS 的 `827b48379bf52fc0272654afe54f682f7eb77036`。
- [公开 Qatlib 发布提交](https://github.com/quantum-atlas-ai/qatlib/commit/93adf0b6c772cbd59b1197a7b3b9135548edb82f) 的 Build、Lint 和 Cache 通过，精确版本的 R2 清单返回 HTTP 200。历史证明回执各自保留受测版本与公理依赖。
- 整题验收以任意完整正交基族的最大元定理为准。定理须消去全部证书前提，传递公理闭包只允许 `propext`、`Classical.choice`、`Quot.sound`。
