# MUB6 摊销路线：避免逐球重验证的可行性与实测基线

本文件回答"能否不逐球验证"。结论：**球数（≈覆盖数）在既定证书下不可压缩，但每球成本可以压缩 1–2 个数量级**；三个筛选实验已给出实测证据。回执与数据见文末。计划入口在 [README](../README.md#并行开发计划)。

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

### 筛选 C：Stage C 打包判定微基准（最大杠杆，正向）

在同一暖导入闭包里用**单定理 `decide +kernel`** 评估 Seed2 第 0 行的真实判定函数（755 列，755/756 列为行内保留边由图位析取覆盖）：

| 路线 | 每对内核耗时 | 每球 286,903 对外推 |
| --- | --- | --- |
| 原有理算术（`Independent.rowDecision`） | ~68 ms | ~5.5 小时 |
| **整数阈值路线（`DirectThreshold.rowDecision`）** | **~0.4 ms** | **~2 分钟（含导入 ~2 小时按行模块 / 单模块更低）** |

对照当前生产速率 ~124 ms/对（first48 批 94 秒/行）：**阈值路线在求值层面 ~300 倍**。导入固定开销暖态 ~1.9 秒/模块，单定理摊掉 16 对/定理的证明项开销。[微基准回执](../pursuits/mub6/notes/stagec-packed-decide-microbenchmark-20261206.json)

未闭合义务：`DirectThreshold.rowDecision_eq` 的 `valid_for` 前提目前只在首 32 列过核（扩展是机械的但未证）；每球单模块需要全 757 行 hint 表进同一导入闭包（内存待测）；保留边列须按已验收 Row000 的方式经图位析取覆盖。

### 筛选 B：半径表/阈值结构跨球共享（正向）

Seed2 的 8 个标签半径值是 Seed3 的 9 个值的**真子集**（7 个逐位相同 + 1 个同值细网格变体）；发布半径两球完全一致；O/U 密度（24.3% vs 26.7%）、着色掩码数（509 vs 406）、终端格数（20,728 vs 20,653）同量级；标签元组只有中心分量逐球变化。**阈值判定结构（半径值集、36 和阈值表、判定函数形状）跨球共享，逐球差异是数据级**。[结构回执](../pursuits/mub6/notes/stagec-radius-threshold-structure-screen-20261206.json)

### 筛选 A：均匀 C1 常数（需聚类，正向）

在 7 个已捕获投影 packet（seeds 1,3–8）上用精确有理数重验投影 C1 标量预算：

- 单一全局常数集（t3=342/100, t4=473/100, W=141/100）：3/6 失败
- **统一 t3/t4 + 每球 W（W 是数据非常数）：5/6**（seed 4 因自身裕量最紧失败）
- **两簇 t3/t4 + 每球 W：6/6 全过**（低簇 {4,5,6,7} t3=289/100/t4=392/100；高簇 {3,8} t3=342/100/t4=473/100）

结论：C1 相位包络可坍缩为**少量通用定理 + 每球数据模块**，逐球工作降到簇成员检查；需把 packet 捕获扩到全部 2,775 球后全群验证。[筛选回执](../pursuits/mub6/notes/uniform-c1-constant-cluster-screen-20261206.json)

## 4. 修订后的全局测算

| 义务 | 原外推 | 摊销后外推 |
| --- | --- | --- |
| hC1（~2,753 球） | ~2,000 小时（89 模块/球） | 判别式绑定 + 簇化投影 C1：~**100–300 小时**（每球数据模块 + 簇检查，需全群验证） |
| Stage C 全表 | ~55,000 小时 | 阈值路线单定理：**~100–250 小时**（286,903 对 × 0.4 ms + 每球 setup） |
| 非线性 T1（93,855 帽） | 未知（单帽小时级） | 仍是长杆：只能按 kind 模板化 + 打包，单帽增量待 M2 实测 |
| 其余（T0/leading T1/T3/边球/覆盖） | 组级模板 + 数据绑定 | 同前 |

全验收内核时间从"数万小时"压到 **~3,000–6,000 池小时**（非线性 T1 除外，它是剩余的最大未知数）。4 CPU 池约 1–3 个月；`qatlib-env cloud` 可横向扩。

## 5. 修订后的工程优先级（M2 内）

1. **④' 阈值行引擎定型（最高优先）**：`valid_for` 扩展到全行 + 每球单模块打包（全行 hint 进一个导入闭包）+ 保留边图位析取覆盖——微基准已证 300x 求值速率。
2. **②' C1 簇化路线**：packet 捕获扩批（`batch_seed_c1_direct.py`，上游 pin 827b4837）→ 全群簇验证 → 每球数据模块生成器。
3. **判别式绑定批量化**：每球（角度、框架、矩范数、方向长度）有理数据模块 + 装配消费者。
4. ③ 非线性 T1 组化（G12/G40 模板 + 单帽成本实测）——剩余最大未知。

验收边界不变：微基准/筛选/数值 packet 均不计入任何球的完成；每项落地须过 `valid_for`/`binding_eq`/`CacheBridge` 等价审计与三公理回执。

## 6. 数据与回执索引

- [Stage C 打包判定微基准](../pursuits/mub6/notes/stagec-packed-decide-microbenchmark-20261206.json)
- [半径表/阈值结构筛选](../pursuits/mub6/notes/stagec-radius-threshold-structure-screen-20261206.json)
- [均匀 C1 常数簇筛选](../pursuits/mub6/notes/uniform-c1-constant-cluster-screen-20261206.json)
- [判别式路线](../pursuits/mub6/routes/whole-atlas-discriminant.md) · [最小闭合集](../pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json) · [支配失败](../pursuits/mub6/notes/seed-whole-ball-dominance-allpairs-screen-20261206.json)
