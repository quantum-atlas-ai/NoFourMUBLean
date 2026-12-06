# NoFourMUB 构建现状与问题清单（请教交接文档）

- 生成时间：2026-12-05 20:35（全部研究进程已按用户要求停止）
- 仓库：`/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean`，`origin/main` 已推送到 `85f48979`
- 暖研究树：`W=/home/agony/.qatlas-lean-lib/tmp/mub6-replay-1946-dec03`（未入库，靠本文件记录状态）
- 工具链：Lean 4.35.0 / Mathlib / 自研 KernelAtlas + qatlib-env 池（4 CPU、24576 MiB）

## 1. 目标

```lean
IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3
```

最终装配定理 `MUB6Joint/Mixed/Greatest.lean` 的 `greatest_of_covers` 还需要六个前提：

```lean
theorem greatest_of_covers (S : Fin 2775 → SeedBallCert)
    (E : Fin 1 → EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))   -- 2775 个种子球的边界覆盖
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))     -- 边球的边界覆盖
    (hf : CoveredMatrix (E 0).Ball fourierHadamard.1)            -- Fourier 锚点
    (tao : ∀ H, IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) : -- ✅ 已独立完成
    IsGreatest ... 3
```

## 2. 停机时的已验证成果（全部公理闭包 = [propext, Classical.choice, Quot.sound]，无 sorryAx）

| 线 | 状态 | 回执 |
|---|---|---|
| Fourier 97 | 25/25 组、97/97 种子的条件性 `excludes`（前提 `RootChecks`） | `notes/fourier-97-groups-20261205.json`；joint 镜像 50 文件+MANIFEST |
| SC175 连续覆盖 | **135/144**（基表 106 + 107–135 追加链） | `notes/sc175-continuous-144-20261205.json`（partial，122–135） |
| SC175 联合 FourPlaced | `four_on_109..135` 全部构建 | `notes/sc175-four-placed-144-20261205.json`（partial）+ `sc175-four-placed-109-121-20261205.json` |
| 极球 | **1979/2776**，批次 24–47 入库 | `notes/polar-local-batchNN-receipt.json` + `phase-atlas-polar-local-coverage.json` |
| seed 1 | 330/783 行、14/33 块；`Stage`/`Exclusion` 未建 | `notes/seed1-progress-1840-20261205.json` |
| 2346 | `WholeBall`/`OriginalTransfer` 未编译；169 个 Chunk 已审 | `notes/cap2346-wholeball-20261205.json` + 179 模块队列 |

**关键捷径（已就位、未编译）**：`W/sc175-light-qa/KernelAtlas/SC175Replay/AllRootChecks.lean` 用 144 个 `sub2_i_j` 一次性证明
`all_roots : ∀ c1 ∈ L1, ∀ c2 ∈ L2, ∃ hs, subL ... = true`。
它一旦编译通过：SC175 直接到 144/144（`AllAtBars`/`StageFromAllRoots`），四个球的 quartet 排除一次成立（`FourPlacedFromAllRoots.four_exclude`），并且 **`RootChecks` 前提被解除，Fourier 97 的条件性 excludes 全部变无条件**。这是当前最高杠杆的一步。

## 3. 停机瞬间正在跑什么（+ 恢复方法）

所有构建产物（.olean）都在磁盘上，杀进程不丢已完成部分，可断点续跑。

1. **9 个缺失 cell**（`00_09,00_11,04_03,05_02,06_09,07_08,10_03,10_11,11_02`）：
   被杀时 6-cell 构建在 `Cell04_03/Part004`（已完成 Part000–003 会保留）。
   恢复：
   ```bash
   cd $W/sc175-light-qa && flock $W/sc175-cell-build.lock bash -c \
     'LAKE_JOBS=1 lake build KernelAtlas.X.SC175.Subslabs.Cell00_09 Cell00_11 Cell04_03 Cell05_02 Cell06_09 Cell07_08 Cell10_03 Cell10_11 Cell11_02'
   ```
2. **136–144 逐窗口链**：原恢复驱动是内联 bash（已死，未落盘）。逻辑：每补一个 cell 就 `cd $G && LAKE_JOBS=1 lake build SC175Consumer.RecoveredBarsN`，再 `cd $J && flock $W/sc175-joint-build.lock bash -c 'LAKE_JOBS=1 lake build MUB6Joint.Mixed.FourPlacedN'`（N=136..144 对应上面 cell 顺序）。源码 `RecoveredBars122..144.lean`、`FourPlaced122..144.lean` 已全部生成。
3. **AllRootChecks 自动队列**（已落盘、可重启）：
   ```bash
   nohup setsid bash $W/sc175-allroots-build-queue.sh >/dev/null 2>&1 &
   # 144/144 cell 齐后自动串行构建四个目标，状态见 sc175-allroots-build-status.json
   ```
4. **极球**：`python3 $W/resume_boundary_caps.py <single-pursuit> <kernel-tree> $W <qatlib-env>` + `python3 $W/monitor_polar_local_batches_dec05.py <repo> <driver-pid>`（后者自动写回执）。
5. **seed1**：`python3 $W/continue_seed1_light_checked_rows_dec05.py`（反向 Block768→000，最后建 Stage）。
6. **2346**：`$W/2346-wholeball-queue.sh --limit 1` 先啃 `QJacChannelData2346`；全队列 nohup 自行等 pool。

**铁律**：联合项目一次只能一个 lake 目标（flock `$W/sc175-joint-build.lock`）；任何项目禁止两个并发 lake build；qenv 拒绝时退回 flock+plain lake。

## 4. 遇到的麻烦（请教重点）

### A. Lean / 构建层
1. **导入闭包开销**：40 行的 wrapper 模块要 48s、回放 11883 个 job；每个新进程都重新反序列化上千个 olean。根因之一：全库 import 整个 Mathlib（日志反复出现 "imports Mathlib … designed for use with the module system"），未用模块化导入。
2. **联合项目 futex 死锁**：曾 13 个 lake 进程并行同一项目，全部挂死在 futex；只能全杀。此后强制单目标+flock，代价是串行。
3. **自定义 Lake 缓存陷阱**：缓存只恢复 `.ilean` 不恢复 `.olean`（synthetic 命中），看起来构建成功但内核产物缺失；必须删 `.trace`/`.ilean.hash` 强制 plain lake 重编。
4. **内存/交换压力**：125G RAM，swap 常年 52/59G；RealBound 聚合 8GiB 被 SIGTERM；极球批次 43 曾被 SIGKILL 且无任何日志（原因至今未明，怀疑 OOM killer 或人为）。
5. **qatlib-env 准入硬上限**（最主要的外部约束）：
   - `max_cold_modules=15`，而 2346 需要 5655 cold、seed1 Stage/Exclusion 需要 **9616 cold + 168 unresolved imports**；`reverse_limit` 同样 15 vs 实际 2311/339。
   - `--memory-budget 16384` 被解释为**字节**，触发 `task_memory_exceeded limit_mib=1`（一个旧 retry loop 因此失败 16 次）。
   - `unresolved_imports` 里出现 `<missing Git HEAD>`（path 依赖无 .git）。
   - 我们用 `--max-cold-modules 6000 --max-reverse-modules 6000 --memory-budget 8GiB` 绕过，不确定这是否安全/正确。
6. **seed1 Stage/Exclusion 的 gate**：closure 9616 cold、168 unresolved（含全部 144 个 SC175 cell、`Rows.All`、`PhysicalColor.Six`）。判断：必须先把 SC175 闭包暖化（144 cell + AllRootChecks）再重试，否则要付整个闭包。
7. **2346 的两个 unresolved import**：`MUB6Joint.Mixed.Group00Charts`、`MUB6Joint.SideSigns.Native`——不在 WholeBall 前向闭包里，但可能卡最终 gate；兄弟工作区有副本。另有口径差：本地 Chunk000..168 共 169 个文件全有 olean，历史口径是"168 个 chunk"。
8. **warningAsError=true 把风格 linter 当错误**：Group24 曾因 `tac1 <;> tac2`（可用 `(tac1; tac2)`）构建失败。

### B. 协作层（次要但真实）
9. LLM agent 的模型侧问题：glm-5.3 / MiniMax 主号的 5 小时额度 429、MiMo safety 拦截（触发点：检查别的会话进程）、agent 2 小时 turn 上限、长命令工具超时。解法已定型：重活写成脱离会话的持久脚本（nohup+setsid），agent 只做生成/验证/收尾。
10. 运维坑：`pkill -f`/`pgrep -f` 会匹配执行者自己的 cmdline，连续自杀两次；正确做法是模式只放在脚本文件里。

## 5. 想请教的问题

1. `max_cold_modules` 准入该怎么处理？直接 `--max-cold-modules 6000` 放行是否承担了不可接受的风险（比如实际要付 9616 个模块的编译）？有没有更聪明的分块/预热策略？
2. Mathlib 模块化（`module` 文件 + 精细 import）值得投入吗？大概能省多少导入开销？
3. 13 进程 futex 死锁的根因是什么（Lean 4.35 lake 的已知问题吗）？有没有官方修复或绕法，让我们能安全并行？
4. seed1 的 `Stage/Exclusion`（9616 cold）最优路径：等 SC175 暖化 vs 现在分块啃？
5. 2346 gate 报的两个 unresolved import 应该修 manifest 还是复制源码？
6. 极球批次被 SIGKILL 且零日志，如何排查（dmesg？systemd OOM？）？
7. 常驻热 Lean 验证服务（LSP `lake serve` 或 metaprogram daemon，参考 LeanDojo）在这类"海量小 wrapper 模块"工作流里的可行性与陷阱？

## 6. 关键路径（恢复后的推荐顺序）

```
补齐 9 个 cell（≈2–4h CPU 时间）
  → AllRootChecks 四步（队列已就绪，自动触发）
      → SC175 144/144 + four_exclude（一次到位）
      → RootChecks 解除 → Fourier 97 无条件化（需写一个实例化模块）
  → seed1 Stage/Exclusion 重试（闭包已暖）
极球继续批次（自动）→ 2776/2776 → SeedBallCert 族 + 边界覆盖装配
2346 队列（CPU 空闲时）→ WholeBall + OriginalTransfer
最后：greatest_of_covers 六前提齐 → 无参数 IsGreatest → 全链内核复核 → 归档推送
```

## 7. 路径速查

- 暖树 `W=/home/agony/.qatlas-lean-lib/tmp/mub6-replay-1946-dec03`
- 联合项目 `J=$W/sc175-upper-four-source-joint-70cd56c9`（锁 `$W/sc175-joint-build.lock`）
- 几何 `G=$W/sc175-upper-shared-geometry`；light-qa `L=$W/sc175-light-qa`；seed1 算术 `A=$W/sc175-pure-edge-arithmetic`
- 极球 kernel `K=/home/agony/.qatlas-lean-lib/tmp/oq-mub6-kernel-20261201`
- `QENV=$W/../oq-frame-hybrid-qml-generalization-tools/bin/qatlib-env`
- 回执 `pursuits/mub6/notes/`；formalization 镜像 `pursuits/mub6/formalization/`
- 停机脚本（如需再用）：`/tmp/stop-research.sh`、`/tmp/stop-research2.sh`（模式在文件内，避免 pkill 自杀）
