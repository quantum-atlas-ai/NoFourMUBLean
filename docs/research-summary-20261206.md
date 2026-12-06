# MUB6=3 研究收口：已证内容、已做努力与"排除性不可简化性"结论（2026-12-06）

本文是 12-06 收口时的状态总结，回答三件事：**已经证明了什么**、**做过哪些研究努力及其结论**、以及**"简化四组互无偏基的排除"这条路到底不可简化到什么程度**。所有数字均附回执；数值筛选一律不计为证明。

## 0. 目标与验收边界

目标定理（Lean 内核内）：

```lean
IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3
```

验收要求：该声明**没有外部证书前提**，且传递公理闭包只含 `propext`、`Classical.choice`、`Quot.sound`。当前状态：全局装配定理已过核，但**全部物理证书字段仍是显式前提**——即"装配骨架已证、证书内容待实例化"。

## 1. 已经证明了什么（内核 + 三公理审计）

### 1.1 全局层（已闭合，不再重做）

| 成果 | 内容 | 回执 |
| --- | --- | --- |
| 全局归约与装配 | `greatest_complete_iff_no_atlas_quartet` 等价；`greatest_of_covers` / `greatest_of_selected_covers`（2,757 个原编号 seed 的 subtype 输入）过核 + 三公理 | [装配](../pursuits/mub6/notes/selected-atlas-conditional-greatest-kernel-20261206.json) · [全索引](../pursuits/mub6/notes/selected-atlas-all-target-index-kernel-20261206.json) |
| 最小闭合集 | cap-target 图唯一终端 SCC = 2,757 seed + Fourier 边球，**双向遍历已证** | [闭合集](../pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json) |
| Tao 轨道排除 | M24/M48/M96 全层物理分类 + Terminal + `tao_excludes` 闭合 | [Tao](../pursuits/mub6/notes/tao-orbit-exclusion-70cd56c9.json) |
| SC175 | 144/144 有限根（`ReplayRoots.all_roots`，**仅 propext**）+ 发布半径连续覆盖 + StageC 四球排除 | [全根](../pursuits/mub6/notes/sc175-all-roots-kernel-20261206.json) · [连续排除](../pursuits/mub6/notes/sc175-full-continuous-stage-exclusion-kernel-20261206.json) |
| Fourier 97 | 整体索引/计数/中心界 + **无有限根前提**的 `excludes_affine_all` + 97 行置放 | [整体](../pursuits/mub6/notes/fourier97-whole-enclosures-kernel-20261206.json) · [置放与排除](../pursuits/mub6/notes/fourier97-placement-and-affine-exclusion-kernel-20261206.json) |
| 判别式严格性 | **2,775 个端点已内核证明 >1/2**；通用 Laurent/Taylor/张量定理全过核 | [路线](../pursuits/mub6/routes/whole-atlas-discriminant.md) |

### 1.2 球级证书（已闭合的样本）

- **整球 C1（hC1）**：首球（`CertifiedFirstSeed.excludes`，741 行 274,170 对）、Seed1（59/59 模块，268 叶覆盖原域）、Seed2、Seed3 均完成，且独立 `source_exact` 消费者过核。
- **Stage C 物理图**：Seed1 496/783 行 + 144/144 窗口连续覆盖 + 排除消费者；Seed2 实际图 132 模块 `no_two_six_actual` + 757 标签缓存 + 阈值行 0–23 + 保守图 [0,168)；Seed3 原捕获图 116 模块着色 + 744 标签缓存。
- **边界覆盖（hs 一侧）**：2,086/2,776 方向球 `sphereCovered`；677 个缺失球源全恢复（132,801 顶点）；Edge0000 官方 2,036 模块源全恢复。
- **转移语义**：T0 通用语义 + 46 帽 + 87 非零绕数全批；leading T1 通用 + Seed2 10 帽；非线性 T1 通用 tube；Seed3 G12/G40 全部真带权算子 + G12 两帽 anchored strict。
- **Cap2346（D 线）**：QJac 84 分片 + 原 `interval`/`jet_bound` 全过核；前向队列 90/169 对象。

### 1.3 仍是缺口（按最终定理的义务）

| 义务 | 已有 | 剩余 |
| --- | --- | --- |
| 种子证书 `SeedBallCert` | **4/2,757** 过 hC1（首球 + 1/2/3）；LocalMethod 仅首球 | ~2,753 个 hC1 + 全部普通种子 LocalMethod |
| 边球 `EdgeBallCert` | 源全恢复，首尾 10 行 + 中 32 行过核 | 120,216 行 + Tables/Result + 19,611 帽 |
| 种子边界覆盖 | 2,080/2,757 保留球面 | 677 个保留球面 + 边球覆盖 |
| T0 / T1 / T3 转移 | ~150 帽 / 通用接口 + Seed2 10 帽 / 分类完成 | 12,391 帽 / 103,452 帽 / 161 帽 |
| Fourier 锚 | 97 条件排除过核 | all-97 LocalMethod 联合 + 每行 C1 字段 |

## 2. 研究努力与结论

### 2.1 "能不能不逐球验证"——三条路径全部关闭（结论：不可简化）

1. **闭合集不可约**：cap-target 图唯一终端 SCC = 2,757 seed + Fourier 边球，双向遍历已证。**任何非空闭合证书集都包含它们**；换锚点只能免 `hf`，免不掉边球义务。
2. **整球支配失败**：S-lemma / 正 LDL 严格包含筛选，在 1,192 个全中心近对与 12,391 个 T0 组上**float 候选为 0**（[全对](../pursuits/mub6/notes/seed-whole-ball-dominance-allpairs-screen-20261206.json) · [T0](../pursuits/mub6/notes/seed-whole-ball-dominance-t0-screen-20261206.json)）。即不存在"用 A 球的证书覆盖 B 球"。
3. **仿射管复用失败**：同排列筛选无完整管包含候选；97 之外的中心已在 SC175 7/40 邻域外。

**数学根因**：排除函数的裕量结构极不均匀——判别式严格性最小 0.5299（6%，很松），但 Fourier 97 自映射 3×10⁻⁵、加权 T1 4.5×10⁻⁶~1.7×10⁻⁵、sharp 标量 3.5×10⁻⁷（极紧）。紧裕量使 worst-case 均摊在转移层失效，覆盖分辨率被迫落到 2,757 球。

### 2.2 "每球成本能不能压"——两个已实测的杠杆（结论：可压缩，但不改义务）

**hC1：定位并消除一个 634 s 的假瓶颈。** `SeedAtlasSeed0003RawFourthSymmetry` 的 `--profile` 显示 type checking 仅 3.23 s，**634 s 全是 `rad_sym` 里 `congr 1` 的 tactic 执行**；换成 `apply congrArg (fun x : ℤ => 2^13*x)` 后模块 **7.4 s** 过核，下游 `RawFourthCheck00` 用新产物复验通过。每球链 3,677 → ~3,050 s（61 → ~51 分钟/球），hC1 总量 ~2,150–2,500 池小时。[回执](../pursuits/mub6/notes/raw-fourth-symmetry-congr-cost-20261206.json)

**Stage C：定位到 O(n) 列表索引，并用树索引实测减半。** Row264 的 profile 分解（每测量独立模块，避免 profile 行对齐歧义）：

| 519 次查找（同一索引区间） | type checking |
| --- | --- |
| `labs2.getD (264+k)`（**List，O(n)**） | **43.6 s** |
| `uHint (264+k)`（**if-else 二分树**） | **1.39 s**（31 倍） |
| `orth` / `cross` | 6.12 s / 4.72 s |
| 行内恒定的 `labs2.getD 264` | 0.58 s（内核 whnf 缓存） |

即**行成本 64% 是随 j 变化的表查找，不是有理/区间算术**；另按 33 段回归（r = 0.906）得每个带 hint 的 joint 对额外 ~0.41 s。原型（[回执](../pursuits/mub6/notes/stagec-tree-lookup-prototype-20261206.json)）：由原 Input 的 783 条字面记录生成深度 10 的平衡树，**原 Input 与原提示函数不动**；`deriving instance DecidableEq for Lab` + 全区间桥接 `labTree_eq` 实测 **51.8 s/seed**；`thresholdPairTree_eq` 符号桥接几乎免费。**行级端到端实测**（[回执](../pursuits/mub6/notes/stagec-tree-row-end-to-end-20261206.json)，两侧同形 33 段、均 exit 0）：列表版 **76.6 s** → 树版 **38.7 s（−49.5%）**。树侧包装 `threshold_segment_tree` 首版病态（15 分钟 CPU 未完成），改用 `segment_congr` + `allNat_congr` 后 exit 0，含包装的 pass000 **2.15 s**、pass512 **0.891 s**（[回执](../pursuits/mub6/notes/stagec-tree-wrapper-resolved-20261206.json)）。投影：行 85.1 → ~42 s（−51%），Stage C ~37,500 → **~18,500 池小时**。

**不划算的候选**：Seed2 的"保守超图"数值预检（joint 检查 64,712 → 38,429，−40.6%）按实测分解只值 ~15% 行成本，却要重证新图 no-two-six + 逐位包含 + 行运输。

**被否决的"更聪明做法"**：Stage C 每对成本压低一个量级，除树索引外**目前没有任何证据支持的路线**。

### 2.3 已被撤回或证伪的结论（诚实记录）

| 撤回项 | 原因 |
| --- | --- |
| Stage C "阈值路线 300 倍求值加速" | 所有整行基准实际 **exit=1**；`allNat` 自顶向下短路 + pilot 截断数据伪影。[修正](../pursuits/mub6/notes/stagec-packed-decide-microbenchmark-20261206.json) |
| hC1 "100–300 池小时" | 低估 7–10 倍，已由 Seed3 实测校准撤回 |
| 全验收 "~3,000–6,000 池小时" | Stage C 主导后撤回 |
| "`Cell = Fin 6 × Fin 6` 的乘积 Fintype 导致 634 s" | profile 证明时间全在 `congr`；该假设实测后撤回，源码无残留 |
| 扁平 Array 布局加速 | 实测**慢 16 倍**，证伪 |
| 整球支配 / 仿射管复用 | 筛选 0 候选 |

### 2.4 环境与工程约束（影响所有外推）

- 本机 **load average 64–134 / 48 CPU，swap 已用 46 GiB**：wall time 只能相对比较，必须用 `--profile` 分解。
- **冷导入是磁盘瓶颈**：同一 9,386 模块导入图冷 479 s / 热 ~3 s；出现过 7 分钟墙钟仅 2 s CPU（主线程 `futex_do_wait`）。因此 worker 必须从**同一只读产物路径**导入以共享页缓存，只有输出 `.olean` 私有。
- **`qatlib-env` 在本机不存在**（不在 PATH，也不在 `/usr/local/bin`、`/usr/bin`、`~/bin`、`~/.local/bin`），AGENTS.md 要求的池包装无法使用。
- 验证链路不是全内存预热、也非容器化（见 README §验证成本与链路基线）。

## 3. 关于"简化 MUB6=4 排除性"的不可简化性结论

把"简化"拆成两个不同的问题，结论**相反**：

**(A) 证明义务（球数）——不可简化。** 2,757 个保留 seed 加 Fourier 边球是任何非空闭合证书集的强制内容（唯一终端 SCC，双向遍历已证）；整球支配筛选 0 候选、仿射管复用 0 候选。根因是裕量结构不均匀：松的 6% 与紧的 3.5×10⁻⁷ 并存，使最坏情况均摊在转移层失效。因此"用更少的球完成排除"在当前证书结构下**没有可行路径**，这不是工程问题而是结构结论。

**(B) 每球计算成本——可简化，且已实测。** 证明义务不变，但每义务的内核时间可压：hC1 每球 −625 s（`congr` 修复，约 −17%）；Stage C 每行 −49.5%（O(n) 列表索引 → O(log n) 树索引），桥接成本 51.8 s/seed 相对 757 行可忽略。两者都不触碰原 Input 与原提示函数，属"新增派生访问器 + 桥接证明"。

**(C) 尚未找到的简化。** 把 Stage C 每对成本再压一个量级（除树索引外）没有证据支持的路线；保守超图不划算；支配与仿射复用已被筛掉。

**一句话结论**：排除四组互无偏基的**不可简化性在证书结构层（球数），不在计算层（每球成本）**。前者是数学结论，后者已实测可减半。

## 4. 收口时的运行状态与下一步

- 全群 C1 packet 捕获批运行中（`batch_seed_c1_direct.py --start 0 --stop 2775`，输出 `.replay/c1-full-capture/`），投影 + 双协议簇筛选 watcher 已挂；本轮收口时 **956/2,775**，无错误。
- seed3 链热缓存 `--profile` 普查（`.replay/chain_profile_survey.py`）**15/108** 模块，**0 个 tactic 热点**；用于复核每球链成本。
- 树修复落地仍需：按 `threshold_segment_tree` 重发全部 757 行/seed，重验 block 与集成模块，并测含包装的完整 33 段行（该次构建因脚本路径 bug 未完成，未重跑）。
- 可选再省：`orth`/`cross` 也改树（实测再省 10.8 s/行）。

## 5. 回执索引（本轮新增）

- [raw-fourth 对称模块 congr 成本](../pursuits/mub6/notes/raw-fourth-symmetry-congr-cost-20261206.json)
- [Stage C 行成本与支配筛选](../pursuits/mub6/notes/stagec-row-cost-and-dominance-20261206.json)
- [冷导入磁盘瓶颈](../pursuits/mub6/notes/environment-io-bound-cold-import-20261206.json)
- [Row264 成本分解](../pursuits/mub6/notes/stagec-row264-cost-decomposition-20261206.json)
- [查找主导与树修复提案](../pursuits/mub6/notes/stagec-lookup-dominance-and-tree-fix-20261206.json)
- [树原型实测](../pursuits/mub6/notes/stagec-tree-lookup-prototype-20261206.json)
- [树行级端到端](../pursuits/mub6/notes/stagec-tree-row-end-to-end-20261206.json)
- [树侧包装解除](../pursuits/mub6/notes/stagec-tree-wrapper-resolved-20261206.json)
