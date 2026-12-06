# NoFourMUBLean 协作规则

本文件适用于本仓的 Lean 主库、重放工程和验证材料。按 README 认领任务，按开发指南选择工程和命令。[并行开发计划](README.md#并行开发计划) · [开发与验证指南](docs/development.md)

## 认领与写入

- 开工时记下基线 Git SHA、`lean-toolchain`、项目的 `lake-manifest.json`。在任务记录中写清原发布索引或区间、完整模块名、可写目录和接收成果的下游定理。来自其他锁的成果注明原锁，集成时在目标锁复验。
- 每条并行开发线使用自己的工作树和可写 Lake 构建目录。同一 cell 内依次消费提示流的分片交给同一人。跨 cell、行块或球冠按互不重叠的范围认领。
- 按实际写入路径确定隔离边界。两个项目若会构建同一份本地 `path` 依赖，就给各线准备私有副本，或让所有写入者使用同一把锁。每棵可写构建树同时只有一个 Lake 驱动。共用的暖树只读，产物复用走 Lake 缓存或经摘要核对的独立副本。
- 转移任务按原来源 seed、group、cap、目标 seed 分领；同一 group 的图可复用，cap 严格内点证书不可相互替代。每条转移最终消费真实球的方向、原操作、绕数和坐标，经 `SeedTargetEHolds` 核验后才登记。数学筛选、FlexGate 建议和候选 Lean 与具名内核消费者分开记录。
- 每批由一名集成者写 joint。变更共享声明时先交付接口，再让各线同步基线。保留其他人的未提交改动。新工作树从提交恢复，另行登记试验所用的未提交输入。

- 物理行任务按原标签索引分领。优先使用 `Independent.RowCert` 与 `emit_seed_independent_rows.py`：昂贵的有理边判定只依赖固定 Input 和本行见证，完整图由集成者在所有行齐备后单独绑定双向 bit；不得将部分图或行证书登记为完整 Stage C。
- 可用精确标签缓存减少 Stage C 重复算术，但必须先使用 `CachedJoint.rowDecision_eq` 与原检查逐项等价，再独立检查每个实际标签的 `Packed` 字段与原 `labelData` 相等。缓存试验、部分行和段不得计为完整物理行；保留真实索引、双方保留位、原提示及物理输入摘要。 独立物理行可选 `--cached`，必须复验其 `CacheBridge.cached_segment`、完整标签绑定与原 `RowCert`；不同模式不得覆盖同一输出。
- 物理捕获重新计算后的 O/U 保留表可能不同于历史 Arb 图；完整图必须由实际原行的保留位生成，并核验每个原对的两个访问方向、提示和原输入摘要。历史图仅用于差分。着色失败保留完整实际图及失败回执，禁止改用历史 coloring、删边或跳过原行；着色候选必须消费同一张已核验的实际图。
- 可单独研究保守超图：仅允许按已记录的原缺边改为 kept（不删任何原保留边），原源与必须保留的 joint 提示逐项相等，生成单独的原→新图、逐行差分及源摘要。必须重新证明新超图无双六团与剩余物理边检查；不得将旧图的 no-two-six 单调迁移到超图，不得把超图证书登记为原图物理全表完成。已经过核的原行可通过具名、已验的逐位增长运输复用；原 orth/unbiased 提示函数和真实 Input 保持不变，运输后仍独立核对新图正反 O/U 四位及唯一原行索引。
- 原提示模块内存不足时允许在私有树中仅作声明不变的 digit-block 分割；用 `split_sc175_hint_module.py --verify` 对照完整原文件和分片源码，保留原摘要、替代模块摘要与最终具名消费者实际导入回执。不得以新数据替换原提示或以单独分片成功计完整 cell。
- C1 中心批必须同时匹配原见证行与原单记录 Lean 源两份清单，并审计每个真实定理。中心根、物理中心、标量 `Bounds.passes` 均不能单独视为整球 `hC1`。 原始 stored-phase Gershgorin 证书不通过时，允许 `--stored-angles-only` 只发真实原相位与三角区间检查；必须另证实际物理 Jacobian 秩及规范左逆，不得给省略的 stored-rank 结论回执。参数化生成器以原证书各标量与已验 Seed3 源的逐字节回归作前检查，任何新 seed 仍逐模块内核验证。

- FlexGate 最新调度按实际周重置压力优先（默认48小时）与共享 Key 的空闲 worker 槽位；调度前及每5–10分钟刷新 `quota_panel.py normal --five-hour-mode paced --strategy balanced --json`，记录实际选择的模型、账户注记、准入时并发数与 worker 回执。多 worker 共用同一 Key 不等于多种模型，也不增加本机 Lean 池容量；仍须独立可写路径与单 writer。

## 调度与恢复

- 共享研究机显式使用同一个 4 CPU、24576 MiB 池。每条叶模块任务从 `--jobs 1 --lean-threads 1` 起步，内存写明单位，如 `6GiB`。按 README 的排期预留集成空间，重任务按实测耗时和峰值调整。
- 对完整模块名先运行 `qatlib-env plan`，确认依赖路径、锁与资源，再在同一工程运行 `run`。把 cold 数和反向失效数作为预估。准入拒绝时排查缺失的前向依赖、拆小目标或等待池容量，保留调度器的资源限制。
- 需要进程组硬限额的任务，启动后核对编译进程所属 cgroup 的 `cpu.max` 和 `memory.max`。回执分别写明池预留、Lean 参数和操作系统实测限额。
- 续跑前根据锁、源码和实际导入重新确认已完成的前驱。用 Lake 导入并检查 `.olean`，其位置可以在共享缓存。保留已有 trace 与暖对象供诊断。长队列逐模块记录退出码、耗时和最后成功的目标。必须同时核对真实子进程返回码与日志；资源失败或信号异常即使外部 time 记录 exit=0 也不能计入验收。

- Lean 4.35 的实验性 header snapshot 本机对照加载实际发生 SIGSEGV（退出 139），不纳入正式验证。采用普通 Lean 的同头批内多声明和实际导入审计，避免重复重导入。

## 证明与合入

1. 在拥有源码的工程中用完整模块名构建。下游另写或复用一个消费者，导入刚验的模块，按发布坐标、半径、索引类型或行区间直接使用其声明。主库严格回归位于 `verification/`，研究工程的消费者位于 `pursuits/mub6/formalization/`。
2. 保持 `autoImplicit = false` 和严格回归的 `warningAsError`。修复触发的 linter。用 `Lean.collectAxioms` 检查具名声明的传递公理，只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。验收时排除 `sorry`、`admit`、新增公理和以待证结论作前提的证明。合法的条件性定理须列明仍需实例化的参数。
3. 集成者从同一工具链和锁的环境复验所有新导入。多份产物出现相同模块名时，比较来源和 SHA-256，解决冲突后再装配。维护已证明范围，区分分片、完整窗口、整块、单球和全局声明。
4. 把可引用的回执写入 `pursuits/mub6/notes/`。记录受测版本、目标与命令、源码及实际导入对象的 SHA-256、退出状态、公理集合、覆盖区间和剩余前提。新增计数按原索引去重，注明取自原暖树、独立工作区还是联合复验。可重建的构建目录和原始日志留在本机。
5. 最终消费者直接要求 `IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3`，在目标锁下检查类型及传递公理，所有外部证书前提均已实例化后才登记全局完成。[当前装配接口](pursuits/mub6/formalization/joint/MUB6Joint/Mixed/Greatest.lean)

- 对原 sharp C1/C2 细界，保留源参数路径与独立法向路径、真实 (W) 及输出 (CW) 的组合范数、正负侧和 mixed-corner 原索引。原 Arb 的 (c,d,a₂,L₃a,q,τ) 数值重复、纯标量积分定理或端点区间重算都不等同于真实导数包络；需同锁逐项证实际张量、方向导数、幅值与根残差。跨不同 setup 的同名模块对象若任一角色哈希不等，禁止直接合并锁；从拟装配的真实前驱锁重新构建候选。

- 原根盒细化须验证同一实际 `actualH`，保留原 h/v 根存在唯一性、中心索引及原强制补全公式；数字矩阵的精细 Gram/LDL、标量预算不替代真正物理矩阵和方向导数误差。分窗若原顶层下界失败，只允许保留原域的细分与具名完整覆盖证明，不修改原球、中心、方向、证书半径或删除失败区域。

- 原 atlas 字段 `k` 仅是 C1 初始四维网格每轴分段数，不是参数维数。保持原 atlas SHA、原 `o=1`/`gauge=hor`、`theta0/Mth/P/U` 的 `4/16/36/144` 精确形状、上游 `1≤k≤64`；不得因 `k=3` 排除任何真实 retained seed，也不得放松实际中心、物理秩、整球严格性或 `direct.passes` 门槛。[源语义回执](pursuits/mub6/notes/c1-atlas-grid-subdivisions-source-audit-20261206.json)
- 全域物理转移可按 `export_selected_atlas_physical_inventory.py` 发出的同锁 `ownerNNNN.json.gz` 分领原 group 与 slot。`owner2775` 只表示 edge，严禁作为 Seed ID。leading T1 必须原 seed 的真实 rows/cols 都是 leading 三角，不能仅按 `weighted_target=false` 推定；非加权但非 leading 独立保留。source ledger、exact rational Gram candidate、公理审计、实际 `SeedTargetEHolds`/`EdgeTargetHolds` 各自登记，不可混计。
