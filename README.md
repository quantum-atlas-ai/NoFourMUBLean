# NoFourMUBLean

这是六维复空间互无偏基问题的 Lean 研究仓库。目标是在 Lean 内核中证明

```lean
IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3
```

已有三组基的构造。四组基的排除仍在验证中，现有全局定理还有待提供的证书字段。最终验收要求上述声明没有外部证书前提，并且传递公理闭包只包含 `propext`、`Classical.choice`、`Quot.sound`。

**公开状态：研究进行中。** 本仓公开的是当前可复验成果与已经明确的后续证明义务，不是已经完成的四基排除证明。

## 从哪里开始

| 入口 | 内容 |
| --- | --- |
| [开发与验证指南](docs/development.md) | 创建私有重放工程、运行具名目标、复验与交接 |
| [摊销路线](docs/amortization-route.md) | 避免逐球重验证的结构分析与三个筛选实验实测 |
| [研究收口总结](docs/research-summary-20261206.md) | 已证内容、研究努力与结论、"排除性不可简化性"的结论（球数不可简化 / 每球成本可减半） |
| [AGENTS.md](AGENTS.md) | 并行任务归属、共享池与内核验收规则 |
| [HANDOVER](pursuits/mub6/HANDOVER.md) | 已验证的具名定理、锁版本、回执和最近缺口 |
| [完整证明记录](pursuits/mub6/proof-plan.md) | 数学路线、算术重放和全局归约 |
| [进度日志](docs/progress-log-20261205-06.md) | 12-05/12-06 全部增量条目与回执（时序） |
| [题卡](questions/mub6.md) | 定理目标和原始问题 |
| [主库源码](QatlibOpenQuestions/OpenQuestions/MUB6) | Lean 定义、三基下界、局部定理和证书消费者 |
| [联合验证源码](pursuits/mub6/formalization/joint) | 原发布矩阵、SC175、Tao 和全局图谱的接合 |
| [回执和输入索引](pursuits/mub6/notes) | 原坐标、源码摘要、实际导入对象和公理审计 |
| [迁移索引](research/history-index.json) | 原分支及提交与筛选后 Git 历史的对应关系 |

`archive/pr-1946`、`archive/oq/*`、`archive/replay-20261205` 是按需 `git fetch` 的远端归档分支（见开发指南），保存 MUB6 专题历史、原 PR 快照与迁移时尚未入库的源码和回执。归档中的候选源码可能未通过内核，回执列出的具名声明及其实际导入决定可引用的范围。

## 并行开发计划

最终装配定理 `greatest_of_selected_covers`（保留 2,757 个原编号 seed 的 subtype 输入）已通过内核与三公理审计，全部物理证书字段仍为显式前提。完成最终定理 = 逐项实例化：每个保留种子的 `SeedBallCert`（几何 + **hC1** 整球解析 + **LocalMethod** 局部排除）、边球 `EdgeBallCert`、两类边界覆盖与逐帽转移、Fourier 锚。

### 已闭合路线（不再重做）

| 路线 | 结论与关键回执 |
| --- | --- |
| 全局归约与装配 | `greatest_complete_iff_no_atlas_quartet` 等价 + `greatest_of_covers` / `greatest_of_selected_covers` 三公理；最小闭合集双向审计（任何非空闭合集 ≥ 2,757 seed + Fourier 边球，唯一终端 SCC）。[装配](pursuits/mub6/notes/selected-atlas-conditional-greatest-kernel-20261206.json) · [闭合集](pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json) · [全索引](pursuits/mub6/notes/selected-atlas-all-target-index-kernel-20261206.json) |
| Tao 轨道排除 | M24/M48/M96 全层物理分类 + Terminal + `tao_excludes` 闭合。[Tao 回执](pursuits/mub6/notes/tao-orbit-exclusion-70cd56c9.json) |
| SC175 | 144/144 有限根（`ReplayRoots.all_roots`，仅 propext）+ 发布半径连续覆盖与 StageC 四球排除。[全根](pursuits/mub6/notes/sc175-all-roots-kernel-20261206.json) · [连续排除](pursuits/mub6/notes/sc175-full-continuous-stage-exclusion-kernel-20261206.json) |
| Fourier 97 | 整体索引/计数/中心界 + 无有限根前提的 `excludes_affine_all` + 97 行置放；剩余仅每行原图匹配与 C1 字段。[整体](pursuits/mub6/notes/fourier97-whole-enclosures-kernel-20261206.json) · [置放与排除](pursuits/mub6/notes/fourier97-placement-and-affine-exclusion-kernel-20261206.json) |
| 种子整球 C1 | 首球（`CertifiedFirstSeed.excludes`，741 行 274,170 对）、Seed1（59/59 模块，268 叶覆盖原域）、Seed2、Seed3 均完成且独立 `source_exact` 消费者过核。[首球](pursuits/mub6/notes/seed0-certified-first-ball-kernel.json) · [Seed1](pursuits/mub6/notes/seed1-complete-c1-source-kernel-20261206.json) · [Seed2](pursuits/mub6/notes/seed2-complete-c1-source-kernel-20261206.json) · [Seed3](pursuits/mub6/notes/seed3-complete-c1-source-kernel-20261206.json) |
| Stage C 图 | Seed1 496/783 行 + 144/144 窗口连续覆盖 + 排除消费者（仅 hsubs/hed 前提）；Seed2 实际图 132 模块 `no_two_six_actual` + 757 标签缓存 + 阈值行 0–23 + 保守图 [0,168)；Seed3 原捕获图 116 模块着色 + 744 标签缓存。[Seed2 图](pursuits/mub6/notes/seed2-actual-physical-color-kernel-20261206.json) · [Seed1 覆盖](pursuits/mub6/notes/seed1-full-continuous-cover-kernel-20261206.json) · [Seed3 缓存](pursuits/mub6/notes/seed3-full-original-label-cache-kernel-20261206.json) |
| 边界覆盖（hs 一侧） | 2,086/2,776 方向球 `sphereCovered`（batch 50）；677 个缺失球源全恢复（132,801 顶点，5 已验）；Edge0000 官方 2,036 模块源全恢复。[覆盖](pursuits/mub6/notes/phase-atlas-polar-local-coverage.json) · [677 源](pursuits/mub6/notes/selected-all-missing-retained-677-original-source-20261206.json) · [Edge 源](pursuits/mub6/notes/edge0000-original-full-source-recovery-20261206.json) |
| 转移语义与 pilot | T0 通用语义 + 46 帽 + 87 非零绕数全批；leading T1 通用 + Seed2 10 帽；非线性 T1 通用 tube；Seed3 G12/G40 全部真带权算子（C/D/A₂/T₃/T₄/CW/AH₂ + 90 幅值）+ G12 两帽 anchored strict。[T0 语义](pursuits/mub6/notes/physical-t0-generic-semantic-kernel-20261206.json) · [87 帽](pursuits/mub6/notes/rounded-t0-winding-all-kernel-20261206.json) · [G12 两帽](pursuits/mub6/notes/seed3-pure-g12-two-original-anchored-caps-kernel-20261206.json) · [G40 T₄](pursuits/mub6/notes/seed3-weighted-g40-true-t4-kernel-20261206.json) |
| Cap2346（D 线） | QJac 84 分片 + 原 `interval`/`jet_bound` 全过核；前向队列 90/169 对象。[QJac 汇总](pursuits/mub6/notes/cap2346-qjac-row-mass-kernel-20261206.json) · [分块消费者](pursuits/mub6/notes/cap2346-qjac-split-proof-kernel-20261206.json) |
| 通用机具 | 融合整行、整数阈值 joint、全标签缓存、独立行 `RowCert`、`ScaledBall`/packed affine Gram、Lake 内容寻址复用审计、import-only 重建 + `Kernel.Environment.replay`。见[进度日志](docs/progress-log-20261205-06.md) |

### 当前缺口（按最终定理的义务）

| 义务 | 已有 | 剩余量 |
| --- | --- | --- |
| 种子证书 `SeedBallCert` | 4/2,757 已过 hC1（首球 + 1/2/3）；LocalMethod 仅首球闭合 | ~2,753 个 hC1 + 全部普通种子 LocalMethod |
| 边球证书 `EdgeBallCert` | 源全恢复，首尾 10 行 + 中 32 行过核 | 120,216 行 + Tables/Result + 19,611 帽 |
| 种子边界覆盖 | 2,080/2,757 保留球面 | 677 个保留球面（源已恢复，两 lane 队列就绪）+ 边球覆盖 |
| T0 转移 | ~150 帽过核（含 ChartMatches 显式） | 12,391 帽 |
| T1 转移 | 通用接口 + Seed2 10 帽 + 2 全局 Gram 行 | 103,452 帽（leading 线性 9,597 / 非线性 93,855） |
| T3 转移 | 分类与精确外点（161 帽均不可删） | 161 帽 |
| Fourier 锚 | 97 条件排除过核 | all-97 LocalMethod 联合（源就绪，待 8 GiB 单跑）+ 每行 C1 字段 |

### 下一阶段证明路线

**M1 · Seed2 全字段样例（关键路径）。** 把 Seed2 做成第一个零显式字段的普通种子证书，作为 2,757 球的模板。剩余：19 帽条件 C2 的 5 条 opposite 非线性转移（走 G12/G40 已验加权路线）与 17 个外部目标物理 chart（走 `PureCorner` 纯矩阵读出），落地 `LocalMethod`；阈值主线 [168,757) 行续跑至 `Rows.All` → `PhysicalColor.Six` → `Stage`/`Exclusion`；9 T0 + 10 leading T1 用已重建原帽图根实例化两端 `ChartMatches`。[C2 装配](pursuits/mub6/notes/seed2-c2-nineteen-assembly-kernel-20261206.json) · [首行](pursuits/mub6/notes/seed2-threshold-row000-complete-kernel-20261206.json)

**M2 · 通用接口冻结（四线并行）。** ① C1 批处理器：以 Seed3 的 89 模块投影路线为模板（direct 对 Seed 4/5/7 失败、投影全过），先跑 Seed6/8（候选就绪，须以真物理 Jacobian 秩替代不通过的 stored-phase Gershgorin）；② C1 簇化路线：12-06 筛选证两簇常数覆盖 6 球样本（固定 τ 协议）；grid-τ 协议（每球 τ 见证）下样本 K=1，单一常数集 + 每球 W 覆盖 7/7——全群 0..2775 捕获批与自动簇筛选管道已启动，待全群确认簇数后出通用定理 + 每球数据模块；③ 非线性 T1：完成 G12 side signs → 真实代表 → `SeedTargetEHolds`（4 消费源已封存），G40 补 true D/A₂/T₀，再按 16 个带权组参数化复用并实测单帽成本；④ **Stage C 阈值行引擎定型**：`IndependentRows` + `CacheBridge` 行级独立证书已以真实行 0 全行 757 对过核（118 s/行墙钟、~124 ms/对，与生产同速——12-06 初版"0.4 ms/对、300x"出自全部 exit=1 的基准，已撤回）；`valid_for` 已覆盖全行。落地 = 757 行续跑 + 图位绑定后置 + 导入摊销（12 Part/行 → 更少模块），价值在行并行与分片验收，非单球成本。短任务：97 Fourier LocalMethod 联合（8 GiB 单跑）。详见[摊销路线](docs/amortization-route.md)。

**M3 · 分层铺开。** 677 缺失球覆盖两 lane × 336；Edge0000 中 32 行窗口模式 → 940 组全队列 → Tables/Result → `EdgeBallCert` + `he`；普通种子按半开索引批（`batch_seed_c1_direct.py`）逐球产出 hC1 + LocalMethod；集成者随完成度实例化 `S` 字段，最后以 `greatest_from_seed` 或 `CoveredMatrix` 实例化 Fourier 锚并做全局公理审计。

验收边界不变：行证书/缓存/数值预检均不计完整 Stage C；条件 cover 不计 C2；索引闭包不计几何闭包；每批附实际导入对象与三公理回执。

### 验证成本与链路基线（12-06 实测）

- 增量内核时间：两日 214 份回执、2,971 个模块构建合计 **24.3 小时** wall（平均 ~29 秒/模块，峰值 7.65 GiB；已回执模块全部 exit 0，失败尝试另记回执）。代表值：Seed2 整球 C1 终装 342.3 s + 独立消费者 7.2 s；SC175 连续排除 480.8 s（峰值 ~7.4 GiB）；融合整行 ~201 s；阈值 joint 32 对 6.15 s（未缓存 10.96 s）；大四阶列表 Gram 160–304 s。
- 按当前单位成本外推：hC1 以 Seed6 候选模板 ~89 模块/球、~30 s/模块计约 2,000 小时池时间（Seed3 实测整链更长）；Stage C 全表与非零绕数 T0 为更长杆。**摊销路线的筛选实验（12-06 实测，筛选 C 已修正）**：C1 两簇常数覆盖 6 球样本、半径阈值结构跨球共享仍然成立（依据为独立的精确有理回执），hC1 实测校准为 **~2,150–2,500 池小时单线程 / 4 路 ~540–625 h**（Seed3 82 模块 3,677 s ≈ 61 分钟/球，12-06 修正后 ~3,050 s ≈ 51 分钟/球：raw-fourth 对称模块的 634 s 全是 `congr 1` 的 tactic 执行，换 `congrArg` 后 7.4 s 过核并经下游复验；摊销只省 ~10–15% 内核时间，初版"100–300 h"低估 7–10 倍已撤回；真正收益是生成化消除每球手证）；Stage C 的"300x 求值加速"已撤回（整行基准实际 exit=1，`allNat` 自顶向下短路 + pilot 截断数据伪影），阈值路线实测与生产同速 ~124 ms/对，Stage C 全表维持 ~4.1–4.7 万池小时量级并成为全验收主导项。全验收回归 Stage C 主导 + 非线性 T1 未知。详见[摊销路线](docs/amortization-route.md)。
- 验证链路**不是全内存预热，也非容器化**：每线使用 git worktree + 私有 Lake 构建树（单 writer），`qatlib-env` 做 4 CPU/24 GiB 池租约与 `--jobs 1 --lean-threads 1 --memory-budget` 预算，systemd 用户 cgroup 的 `cpu.max`/`memory.max` 硬限额；暖树与 Lake 内容寻址产物只读复用（ctime-only 变更须 pinned 内容哈希复核）。Lean 4.35 实验性内存 header snapshot 本机对照 SIGSEGV（退出 139），已排除，导入开销以批内多声明摊销。

## 本地入口

独立开发机上，从使用仓内工具链和依赖锁的仓根构建最大元归约，再运行严格回归。

```bash
lake build QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
lake --no-build lean verification/QatlibOpenQuestionsTests/MUB6AtlasMaximumRegression.lean
```

共享池调度、从 `archive/replay-20261205` 恢复六个研究工程，以及本机保存的联合检查，都有对应的命令。原发布形式化固定在 NoFourMUBS 的 `827b4837` 快照。[开发与验证指南](docs/development.md) · [固定上游源码](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036)

完整全局物理闭合集仍是 2,757 个原 seed 加 Fourier 边球；上述局部进度不是全局定理。
