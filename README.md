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

## 并行工作的初步计划

所有任务以 `main` 的同一提交、Lean 4.35.0 和 [Lake 锁](lake-manifest.json) 为基线。每条任务使用独立分支和工作树。共享本机池时，每个构建使用一个编译进程和一个 Lean 线程，由调度器控制并发。共享类型或接口先通过独立 PR 修改，再让下游更新基线。

| 工作线 | 首批任务 | 交付给集成者 |
| --- | --- | --- |
| SC175 算术与连续覆盖 | 按原发布坐标认领尚未通过的根窗口。优先接第 109 个窗口及已经有算术根的窗口。逐片记录原提示流和实际导入 | 在原发布算子与半径下组合全部 144 个窗口，交付完整 SC175 局部排除 |
| Group00 物理接合 | 分别认领 2346、2569、2598、2634。沿原半径、中心、切架、法向预算验证真实相位和匹配代表。2346 先完成剩余三阶投影行、整球接合及球冠 1 的 2711 转移 | 四个原种子整球排除，以及实际图谱索引上的匹配代表和边界字段 |
| 其余 Fourier 球与普通种子 | Group00 走通后，按发布的 25 个组分批扩至 97 个 Fourier 球。普通种子的物理 Stage C 可独立推进，先复用已验的索引 1 输入 | 每组逐行核验，交付原始索引上的证书和覆盖调用证明 |
| 球面与边球 | 分开认领球面方向覆盖、逐球冠 T0–T3 转移和 Fourier 边球开性。记录源球、目标球、角点重排或绕数 | 用原图谱的球面及转移组成 `SeedBoundaryCoverE` 与 `EdgeBoundaryCover` |
| 首球与 Tao | 首球按已有 144 片算术树和 741 行物理删边回执续跑同锁位点。Tao 保持独立分类和排除，核对联合构建实际导入的对象 | 首球索引 0 的整球排除和 Tao 轨道排除，在最终锁下可直接调用 |
| 全局集成 | 由一人统一修改全局入口。先接 Group00 和首球，再接 97 行、其余种子、全部边界覆盖及 Tao | 无证书前提的最大元定理，以及当前源码上的传递公理审计 |

认领时在 Issue 或 PR 写下发布坐标或分组、依赖的具名定理和预期输出。交接时附基线 SHA、锁版本、验证目标、源码与实际导入 SHA-256、公理审计结果，以及仍需提供的前提。分片通过验收后合入。全局提交在同一 Lake 依赖闭包复验所有关键导入。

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
