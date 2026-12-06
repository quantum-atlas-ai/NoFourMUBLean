# MUB6 摊销路线：避免逐球重验证的可行性与实测基线

本文件回答"能否不逐球验证"。结论（12-06 修正版）：**球数（≈覆盖数）在既定证书下不可压缩；hC1 每球成本可压约一个数量级（判别式 + 簇化）；Stage C 每对成本暂无压缩证据**——初版声称的"阈值路线 300 倍求值加速"出自全部失败的基准运行，已撤回（见筛选 C）。回执与数据见文末。计划入口在 [README](../README.md#并行开发计划)。

## 1. 为什么球数不可压缩（结构层）

最终装配 `greatest_of_selected_covers` 走开闭集 + 连通性论证，每个保留球都需要自己的证书。三条"少球"路径均已被证据关闭：

1. **闭合集不可约**：cap-target 图唯一终端 SCC = 2,757 seed + Fourier 边球（双向遍历已证，[回执](../pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json)）。任何非空闭合证书集都包含它们；换锚点只能免 `hf`，免不掉边球义务。
2. **整球支配失败**：S-lemma/正 LDL 严格包含筛选在 12,391 个 T0 组与全部种子对上均无候选（[T0](../pursuits/mub6/notes/seed-whole-ball-dominance-t0-screen-20261206.json) · [全对](../pursuits/mub6/notes/seed-whole-ball-dominance-allpairs-screen-20261206.json)）。
3. **仿射管复用失败**：同排列筛选无完整管包含候选（[回执](../pursuits/mub6/notes/seed-affine-reuse-screen-20261205.json)）；97 之外的中心已在 SC175 7/40 邻域外。

数学上的根因：排除函数的裕量结构不均匀——判别式严格性最小 0.5299（6%，松），但 Fourier 97 自映射 3×10⁻⁵、加权 T1 4.5×10⁻⁶~1.7×10⁻⁵、sharp 标量 3.5×10⁻⁷（极紧）。紧裕量使 worst-case 均摊在转移层失效，覆盖分辨率被迫到 2,757 球。

## 2. 已在手的摊销（证据层）

| 摊销 | 状态 | 说明 |
| --- | --- | --- |
| 判别式严格性 | **2,775 个端点已内核证明 >1/2**，通用 Laurent/Taylor/张量定理全过核 | hC1 的严格性半边只剩逐球数据绑定（角度+框架→矩→端点）；[路线](../pursuits/mub6/routes/whole-atlas-discriminant.md) |
| LocalMethod 接口 | 已推广为 tree/fourier/direct 三路 | 上游强制 StageCCert；`Mixed.Core` 的 direct 构造器为替代路线留了正式接口 |
| 97 Fourier 复用 | `excludes_affine_all` 无有限根前提 | 剩每行原图匹配与 C1 字段 |

## 3. 三个筛选实验（2026-12-06 实测）

### 筛选 C：Stage C 打包判定微基准（**已修正：初版速率无根据，300x 撤回**）

初版在同一暖导入闭包里用单定理 `decide +kernel` 评估 757 列全行，声称原有理路线 ~68 ms/对、阈值路线 ~0.4 ms/对（~300 倍）。**这两个速率全部撤回**：所有整行基准实际 exit=1（decide 失败），`.bench.time` 记录了返回码但初版回执忽略了它；`allNat n f` 自顶向下求值（先算第 n−1 列、`&&` 短路），失败运行只求值了最顶列；且基准 import 的是 pilot 截断行数据（列 755/756 为 false 的数据伪影），真实行 0 数据下同一路线在 752..756 为 true 且已过核。[修正回执](../pursuits/mub6/notes/stagec-packed-decide-microbenchmark-20261206.json)

**有效实测**（全部 exit=0 的完整行）：

| 测量 | 数值 |
| --- | --- |
| 阈值路线真实行 0（757 对，12 个 Part 模块，row000-complete） | 墙钟 118.05 s/行，每 Part 7.5–13 s，净判定 ~124 ms/对 |
| 生产阈值线新鲜行 24–47（first48 批，288 个 Part） | 每 Part 均值 8.15 s，Parts 净 ~97.8 s/行（~721 对/行），全程 ~106 s/行 |
| pilot 32 对 joint（既有回执，一致性检验） | 6.15 s（缓存）/ 10.96 s（未缓存）——本就与 ~0.1–0.14 s/对一致 |

结论：**阈值路线与生产同速，无求值层加速**。它的真实价值是（1）行级独立——`IndependentRows` + `CacheBridge` 让每行成为可独立过核的证书，图位绑定后置给集成者，支持行并行与分片验收；（2）`valid_for` 已是全行（row000-complete 以 `hi : i < 757` 全行使用），初版"仅前 32 列已证"的义务已由完整行构建关闭；（3）剩余可落地的是导入摊销：12 Part × ~2 s 暖导入 ≈ 24 s/行，单模块/行可省 ~30%，单模块/表更多（内存未测）。

未闭合义务：每对 ~0.1 s 的成本结构下，Stage C 总量仍是主导项；把每对成本压低一个量级**目前没有任何证据支持的路线**，需要新的结构性想法（见 §5）。

### 筛选 B：半径表/阈值结构跨球共享（正向）

Seed2 的 8 个标签半径值是 Seed3 的 9 个值的**真子集**（7 个逐位相同 + 1 个同值细网格变体）；发布半径两球完全一致；O/U 密度（24.3% vs 26.7%）、着色掩码数（509 vs 406）、终端格数（20,728 vs 20,653）同量级；标签元组只有中心分量逐球变化。**阈值判定结构（半径值集、36 和阈值表、判定函数形状）跨球共享，逐球差异是数据级**。[结构回执](../pursuits/mub6/notes/stagec-radius-threshold-structure-screen-20261206.json)

### 筛选 A：均匀 C1 常数（需聚类 → 样本上已可单簇，正向）

在 7 个已捕获投影 packet（seeds 1,3–8）上用精确有理数重验投影 C1 标量预算：

- 单一全局常数集（t3=342/100, t4=473/100, W=141/100）：3/6 失败
- **统一 t3/t4 + 每球 W（W 是数据非常数），固定每球 packet 记录的 τ：5/6**（seed 4 因自身裕量最紧失败）
- **固定 τ 协议下两簇 t3/t4 + 每球 W：6/6 全过**（低簇 {4,5,6,7} t3=289/100/t4=392/100；高簇 {3,8} t3=342/100/t4=473/100）
- **grid-τ 协议（按候选重优化 128 点 τ 网格 = 通用定理 + 每球 τ 见证的正确语义）下：K=1，单一常数集 (342/100, 473/100) + 每球 W 覆盖全部 7 球**。两种协议的输入逐项一致（W 取 base packet `lower.W`，其余取投影 packet `direct`），差异仅 τ 是否重选；12-06 回执的 5/6 结论已在固定 τ 协议下复现（含 seed 1 时 6/7，仅 seed 4 失败）。[可复用筛选脚本](../pursuits/mub6/experiments/screen_c1_uniform_clusters.py)

结论：C1 相位包络可坍缩为**少量通用定理 + 每球数据模块**——grid-τ 语义下样本只需一簇；需把 packet 捕获扩到全部 2,775 球后全群验证（捕获批与自动簇筛选管道已于 12-06 启动，见[扩批回执](../pursuits/mub6/notes/c1-packet-capture-expansion-20261206.json)）。

## 4. 修订后的全局测算（12-06 修正版）

| 义务 | 原外推 | 修正后外推 |
| --- | --- | --- |
| hC1（~2,753 球） | ~2,000 小时（89 模块/球 × 30 s，实测偏高：Seed3 实测 ~61 分钟/球） | 判别式 + 簇化后 **~2,600–3,000 池小时单线程 / 4 路 ~650–750 h**（Seed3 实测 82 模块 3,677 s：raw-fourth 链 1,866 s、raw-third 479 s、geometry 392 s（Strict 235 s 由判别式替代）、list-gram 534 s…；摊销只省 ~10–15% 内核时间，真正的收益是**生成化**消除每球手证——[耗时校准](../pursuits/mub6/notes/seed3-hc1-kernel-time-calibration-20261206.json)。初版"100–300 h"低估 7–10 倍，已撤回。**12-06 修正**：raw-fourth 对称模块的 634 s 全部是 `rad_sym` 里 `congr 1` 的 tactic 执行（该模块 `--profile` 实测：type checking 仅 3.23 s），换成 `congrArg` 后模块 7.4 s 过核、下游 `RawFourthCheck00` 复验通过——raw-fourth 链 1,866 → ~1,240 s，整链 3,677 → ~3,050 s ≈ 51 分钟/球，hC1 总量降到 **~2,150–2,500 池小时单线程 / 4 路 ~540–625 h**（[回执](../pursuits/mub6/notes/raw-fourth-symmetry-congr-cost-20261206.json)；整链数字待热缓存 profile 普查复核） |
| Stage C 全表 | ~55,000 小时 | **~41,000–47,000 池小时**（757 行 × ~15–17 h/表 × 2,757 表，行长递减与导入摊销计入；阈值路线无求值加速）。初版"100–250 小时"撤回 |
| 非线性 T1（93,855 帽） | 未知（单帽小时级） | 仍是长杆：只能按 kind 模板化 + 打包，单帽增量待 M2 实测 |
| 其余（T0/leading T1/T3/边球/覆盖） | 组级模板 + 数据绑定 | 同前 |

修正后全验收内核时间由 **Stage C 主导（~4 万池小时量级）**，加上 hC1 的 ~2,150–2,500 池小时（Seed3 实测 57 分钟/球摊销后，12-06 `congr 1` 修正后 ~51 分钟/球；生成化消除手证但不减内核时间）与非线性 T1 的未知项。初版"全验收 ~3,000–6,000 池小时"撤回。4 CPU 池下 Stage C 一项即 ~1.2 年墙钟；`qatlib-env cloud` 横向扩是必要的，或者需要把每对成本压低一个量级的新结构性想法（当前无证据支持的候选）。

## 5. 修订后的工程优先级（M2 内）

1. **②' C1 簇化路线（最高优先，已证杠杆）**：packet 捕获扩批（`batch_seed_c1_direct.py`，上游 pin 827b4837）→ 全群簇验证 → 每球数据模块生成器。收益是**生成化**（74 模块/球从手证变为发射模板）+ 判别式替代 Strict（235 s/球）；内核时间仅降 ~10–15%，总量 ~2,600–3,000 池小时（实测校准）。降本的最大杠杆是 raw-fourth 链（31 分钟/球）的结构化或批量化——其中最大单项（对称模块 634 s）已由 `congr 1` → `congrArg` 消除（-625 s/球），剩余 ~930 s/球在 10 个 `RawFourthCheck` 模块的 `decide +kernel` 数值判定（每模块 ~85–100 s 内核时间，已确认为真实数值工作而非冷导入）。
2. **④' Stage C 行引擎定型（工程价值，非速率）**：`IndependentRows` + `CacheBridge` 行级独立证书定型 → 行并行生产 + 图位绑定后置 → 导入摊销（12 Part/行 → 更少模块/行，内存实测）。诚实预期：~30% 节省 + 并行度，不是单球成本的数量级压缩。
3. **Stage C 结构性降本（已定位最大杠杆：O(n) 列表索引）**：Row264 的 `--profile` 实测 wall 567.9 s 中 import 479 s（冷、磁盘饱和）、**type checking 85.1 s**、tactic 仅 0.34 s——**Stage C 没有 `congr` 那类 tactic 病态**。逐项隔离测量（每测量独立模块）：`labs2.getD j`（**List，O(n)**）519 次 = **43.6 s**，而 `uHint (264+k)`（**if-else 二分树**）同样 519 次只要 **1.39 s**（**31 倍**）；`orth j` 6.12 s、`cross j` 4.72 s；行内恒定的 `labs2.getD 264` 被内核 whnf 缓存，仅 0.58 s。即**行成本 64% 是随 j 变化的表查找，不是有理/区间算术**。按 33 个 16 对分段回归（r = 0.906）另得：每个带 hint 的 joint 对额外 ~0.41 s（Row264 有 78/519 个）。**提案**：按 hint 的形状为标签记录派生二分树 + 每 seed 一次全区间桥接证明（实测 ~61 s），行改读树；**原型已构建并实测**（[回执](../pursuits/mub6/notes/stagec-tree-lookup-prototype-20261206.json)）：平衡 if-else 树（深度 10）由原 Input 的 783 条字面记录生成，原 Input 与原提示函数不动；`deriving instance DecidableEq for Lab` + `labTree_eq`（全 783 区间记录相等）实测 **51.8 s/seed**；`thresholdPairTree_eq` 符号桥接通过且几乎免费。分段对照（均 exit 0）：段 0（j≈264）3.18 → **2.27 s（−29%）**，段 512（j≈779）2.01 → **0.765 s（−62%）**，节省随索引增长与 O(j) 一致。**行级端到端已实测**（[回执](../pursuits/mub6/notes/stagec-tree-row-end-to-end-20261206.json)，两侧同形 33 段、均 exit 0）：列表版 33 段 type checking 合计 **76.6 s**，树版 **38.7 s（−49.5%）**，与分量投影一致。生产行的 85.1 s 与列表版义务 76.6 s 之差 ~8.5 s 是 `checkPair` 陈述 + `threshold_segment` 包装的固定开销（约 10%）；若树侧包装同价，行 85.1 → ~47 s，Stage C ~37,500 → **~19,000–21,000 池小时**。**包装阻塞已解除**（[回执](../pursuits/mub6/notes/stagec-tree-wrapper-resolved-20261206.json)）：`threshold_segment_tree` 改用 `segment_congr` + `allNat_congr`（两支 `Eq.trans` 方向互换后）exit 0；实测含包装的 pass000 **2.15 s**、pass512 **0.891 s**（对照列表版 3.18 / 2.01 s，即 −32% / −56%），包装本身在噪声内。行投影 ~42 s（−51%）、Stage C **~18,500 池小时**。仍需重发全部 757 行/seed 并重验 block 与集成模块。若 `orth`/`cross` 也改树再省 10.8 s/行；AGENTS.md 要求真实 Input 与原提示函数不变，故必须是"新增派生访问器 + 桥接证明"，并重发全部 757 行/seed、重验 block 与集成模块。相比之下，Seed2 已有的"保守超图"数值预检（joint 64,712 → 38,429，−40.6%）只值 ~15% 行成本却要重证新图 no-two-six，**不划算**。另一杠杆是**保持导入温热**（同一导入图冷 479 s / 热 ~3 s）。任何候选先做诚实微基准（整行、真实数据、exit=0、与既有回执交叉核对）再入计划。[分解回执](../pursuits/mub6/notes/stagec-row264-cost-decomposition-20261206.json) · [查找主导与树修复](../pursuits/mub6/notes/stagec-lookup-dominance-and-tree-fix-20261206.json)
4. 判别式绑定批量化：每球（角度、框架、矩范数、方向长度）有理数据模块 + 装配消费者。
5. ③ 非线性 T1 组化（G12/G40 模板 + 单帽成本实测）——与 Stage C 并列的两大成本未知项。

验收边界不变：微基准/筛选/数值 packet 均不计入任何球的完成；每项落地须过 `valid_for`/`binding_eq`/`CacheBridge` 等价审计与三公理回执；**基准速率必须核对真实子进程返回码**（筛选 C 的教训：exit=1 的失败运行不得外推）。

## 6. 数据与回执索引

- [Stage C 打包判定微基准](../pursuits/mub6/notes/stagec-packed-decide-microbenchmark-20261206.json)
- [半径表/阈值结构筛选](../pursuits/mub6/notes/stagec-radius-threshold-structure-screen-20261206.json)
- [均匀 C1 常数簇筛选](../pursuits/mub6/notes/uniform-c1-constant-cluster-screen-20261206.json)
- [判别式路线](../pursuits/mub6/routes/whole-atlas-discriminant.md) · [最小闭合集](../pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json) · [支配失败](../pursuits/mub6/notes/seed-whole-ball-dominance-allpairs-screen-20261206.json)
