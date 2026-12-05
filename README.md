# NoFourMUBLean

这是六维复空间互无偏基问题的 Lean 研究仓库。目标是在 Lean 内核中证明

```lean
IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3
```

已有三组基的构造。四组基的排除仍在验证中，现有全局定理还有待提供的证书字段。最终验收要求上述声明没有外部证书前提，并且传递公理闭包只包含 `propext`、`Classical.choice`、`Quot.sound`。

## 从哪里开始

| 入口 | 内容 |
| --- | --- |
| [HANDOVER](pursuits/mub6/HANDOVER.md) | 已验证的具名定理、锁版本、回执和最近缺口 |
| [完整证明记录](pursuits/mub6/proof-plan.md) | 数学路线、算术重放和全局归约 |
| [题卡](questions/mub6.md) | 定理目标和原始问题 |
| [主库源码](QatlibOpenQuestions/OpenQuestions/MUB6) | Lean 定义、三基下界、局部定理和证书消费者 |
| [联合验证源码](pursuits/mub6/formalization/joint) | 原发布矩阵、SC175、Tao 和全局图谱的接合 |
| [回执和输入索引](pursuits/mub6/notes) | 原坐标、源码摘要、实际导入对象和公理审计 |
| [迁移索引](research/history-index.json) | 原分支及提交与筛选后 Git 历史的对应关系 |

`archive/pr-1946` 保留原 PR 快照。`archive/oq/*` 和 `archive/oq-remote/*` 保存 MUB6 专题历史。`archive/replay-20261205` 保存迁移时尚未入库的 Lean 源码、生成器、算术输入和续跑回执。归档中的候选源码可能未通过内核，回执列出的具名声明及其实际导入决定可引用的范围。

## 并行工作计划

首轮建议四个 agent。最能缩短工期的是并行完成 Group00 的真实整球延拓和 SC175 的连续覆盖。两条线汇合后，先让原种子 2346 从有理数包络走到 SC175 局部排除，再由全局图谱在对应的原始下标调用。首球和 Tao 可以沿各自的回执同时推进。

### 第一轮分工

| 负责人 | 先做什么 | 交付给集成者 |
| --- | --- | --- |
| 1 · 2346 整球 | 复用已审计的三阶 Gram 界，补齐高阶余项和法向导数的整球界，构造原发布半径内的真实相位延拓与匹配代表 | 2346 的具名匹配代表、SC175 局部排除和原图谱下标的调用证明 |
| 2 · 其余 Group00 种子 | 分别推进 2569、2598、2634 的真实导数和残差界。逐种子沿用原中心、切架、半径与法向预算 | 三份同接口的整球结果。每个原种子的物理和算术证明可单独验收 |
| 3 · SC175 覆盖 | 按发布坐标认领。优先把已有整数根的窗口接到连续排除，同时补缺失的整数根。先完成 `(4,11)` 在 Group00 汇总中的实际调用 | 各窗口的原提示词、整数根、连续排除与汇总调用回执，最终在原发布算子和半径下覆盖全部 144 个窗口 |
| 4 · 首球、Tao 与集成 | 首球沿 144 片算术树和 741 行物理删边回执续跑。Tao 沿独立分类和排除回执续跑。并行核验两个提供者，并集中维护全局入口 | 在同一依赖闭包调用首球索引 0 和 Tao 轨道排除，并核对 Group00 定理在原始下标上的调用 |

截至 2026 年 12 月 5 日，四个 Group00 标量预算均已通过 Lean 核验。SC175 的整数根、原半径连续排除和 Group00 实际调用分别是三道验收。各工作线认领前用最新具名回执确定接续坐标。[Group00 标量回执](https://github.com/quantum-atlas-ai/NoFourMUBLean/tree/7a63438c) · [窗口回执示例](https://github.com/quantum-atlas-ai/NoFourMUBLean/blob/01beeb1e/pursuits/mub6/notes/sc175-cell01-06-continuous.json)

### 扩大并行范围的验收点

1. **2346 端到端通过后**，用同一接口接入其余三个 Group00 种子。空出的 agent 可以独立推进 2346 球冠 1 到 2711 的实际转移，以及 Fourier 边球开性。
2. **四个 Group00 种子均被全局图谱调用后**，按发布记录的 25 个分组分发其余 93 个 Fourier 种子。每批保留原发布下标、半径和范数界。普通种子的物理 Stage C 可以独立推进，从原图谱索引 1 开始。球面方向覆盖和逐球冠 T0–T3 转移也可以分别认领，交付对应的 `SeedBoundaryCoverE` 或 `EdgeBoundaryCover` 字段及实际调用。
3. **全部输入齐备后**，由一名集成者在同一 Lake 依赖闭包复验首球、Tao、97 个 Fourier 球、其余普通种子以及种子和边球的边界覆盖。验收时用 `#check` 核对完整正交基的最大元定理已经没有外部证书前提，再用 `#print axioms` 核对传递公理闭包只含 `propext`、`Classical.choice`、`Quot.sound` 中的公理。

### 工作树、任务卡与共享池

- 每轮从同一个 `main` 提交、Lean 工具链与 [Lake 锁](lake-manifest.json) 出发。每项任务使用独立分支和工作树。旧锁回执沿原锁重放，接入当前集成提交时核对实际导入对象。共享类型或定理签名由集成者收敛到一个 PR，下游在签名确认后更新基线。
- 认领 Issue 或 PR 时记录原发布坐标或分组、负责修改的 Lean 模块、上游具名定理、预期交付的声明和验收命令。SC175 单窗口、单种子整球、单球冠转移都适合作为独立交付。若依赖尚未通过，可先准备本片源数据和证明，等具名回执发布后再提交联合验证。
- 当前本机共享池为 **4 核、24 GiB**。每个构建使用一个编译进程和一个 Lean 线程，内存沿该目标的验证回执设置。把 2346 整球接合、SC175 汇总等能解除下游阻塞的目标排在批量重放前。同一 Lake 工作树同一时刻只跑一个构建，独立工作树由共享池调度。到达逐片检查点后再续跑，让新任务直接从已审计的分片继续。
- 交付回执附基线提交、工具链与依赖锁、具名声明、验证命令、受测源码和实际导入对象的 SHA-256、公理审计结果，以及剩余证书前提。集成者按依赖顺序处理 PR，并在全局消费者中复验关键声明的实际导入。进度以通过内核并能被下游调用的声明计量。

## 本地入口

```sh
git clone --single-branch git@github.com:quantum-atlas-ai/NoFourMUBLean.git
cd NoFourMUBLean
lake build QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
```

该目标检查完整正交基框架中的最大元归约。高开销目标可用共享池中的 `qatlib-env` 定向调度。依赖以提交中的 manifest 为准。

从已归档的联合算术工程续跑时，在主工作树中执行

```sh
git fetch origin archive/replay-20261205:refs/remotes/origin/archive/replay-20261205
git worktree add --detach ../NoFourMUBLean-replay origin/archive/replay-20261205
python3 scripts/prepare_replay.py ../NoFourMUBLean-replay
cd .replay/work/sc175-upper-four-source-joint-70cd56c9
```

准备脚本复制源快照并重定位 Lake 的本地依赖。一些历史 Python 生成器携带原机器路径。原始发布形式化固定于 [NoFourMUBS 的 827b4837 快照](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036)。
