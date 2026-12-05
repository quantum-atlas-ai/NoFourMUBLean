## 研究贡献登记

| 字段 | 内容 |
| --- | --- |
| 问题 | [Existence and Complete Exclusion Certificates for Four MUBs in Six-Dimensional Complex Space](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/main/questions/mub6.md)（`mub6`） |
| 贡献范围 | 在 OQ `main` 的 `9c5b2311e1c0e3d298327b9142b8aa32cac4692a` 上接续已关闭的 [#1946](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)，把公开 Qatlib 锁对齐至 `93adf0b6c772cbd59b1197a7b3b9135548edb82f`。合入差异包含原始 Fourier、首球和 Tao 证书的阶段性 Lean 证明。最终上界仍需在 Lean 内构造完整覆盖、边界转移及局部排除证书。 |
| 材料与验证 | [研究交接和各项源码回执](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/pursue/mub6-fourier-sc175-20261204/pursuits/mub6/HANDOVER.md)、[全局证明计划](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/pursue/mub6-fourier-sc175-20261204/pursuits/mub6/proof-plan.md#kernel-atlas)。已对照目标 `main` 通过静态门禁及 `git diff --check`，并通过 400 项 Python 测试。对照新锁，9,761 份正式 Lean 与严格回归源码的直接 Qatlib 导入路径全部存在。新锁下的完整基等价定理、Fourier 仿射包络和发布 Fourier 边回归目标已通过构建。完整基等价定理与四个原始仿射包络已通过具名传递公理审计，仿射包络的独立源码重验已通过，所得对象与缓存逐字节相同。 |
| 评价入口 | 本 PR 的完整版本未获独立评价。原 PR 及已归并的范围见研究交接。 |

## 本 PR 的累计成果

- 目标是证明六维复空间中两两互无偏的完整正交基最多有三组。Lean 已有三基构造；全局消费者把证书的四基排除转换为完整正交基计数的最大元为 3。
- 原 Fourier 种子 2346、2569、2598、2634 的整域有理数包络已接到同一个真实 SC175 相位代表。四个发布相位窗口已按原半径给出连续分类。SC175 的 79/144 个发布窗口已有整数物理检查，合计 337,848 个原提示词。Lean 已核验物理边的交换对称性，因此重放升序标签对即可覆盖两个方向，共需检查 83,436 对。 标签对 (0,297) 的两个发布联合乘子已通过 Lean 和公理审计。升序删边的首尾两行共 409 对已通过内核。38 个窗口已有连续覆盖，其中 9 个已在原发布半径下消去算子与半径前提。真实侧块根到 36 个物理矩阵条目的矩形包络已通过通用定理的内核与公理审计。四个中心的逐项数值检查、整球排除以及对 97 个源种子的推广仍待完成。
- 首球的 741 行、274,170 个无序标签对已接到物理图排除。相位树已有 134/144 片的具名整数或原几何回执。全树覆盖需要与已验图排除接合。
- Tao 的 M24 层已经覆盖全部 775,680 个原序候选及 9,611 个物理模板。已接入第 43 批回执，M48 含物理适配的完整批次覆盖至 393,216。第 44 批的候选分类已通过内核及公理检查，算术覆盖延伸至 425,984。第 44 批物理适配、后续分片、M96 与终止层仍待核验。

## 固定版本及验收边界

- 历史 PR 的最终 head 为 `b065cb13d27e217358bc14fcf86af7a993485ca5`。本分支接回的本地研究提交为 `2948b40d3f7addd5e9afb1d80d65f4f82083664c`。发布数学数据固定为 NoFourMUBS 的 `827b48379bf52fc0272654afe54f682f7eb77036`。
- [公开 Qatlib 发布提交](https://github.com/quantum-atlas-ai/qatlib/commit/93adf0b6c772cbd59b1197a7b3b9135548edb82f) 的 Build、Lint 和 Cache 通过，精确版本的 R2 清单返回 HTTP 200。历史证明回执各自保留受测版本与公理依赖。
- 整题验收以任意完整正交基族的最大元定理为准。定理须消去全部证书前提，传递公理闭包只允许 `propext`、`Classical.choice`、`Quot.sound`。
