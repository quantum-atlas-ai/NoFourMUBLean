# MUB6 并行开发试验与下一轮排期

试验基线为主仓 `85f48979`、归档 `65c4c3ee`、Lean 4.35.0、Qatlib `70cd56c9`。三个开发者各取独立工作树，分别负责恢复脚本、SC175 算术和 seed 1 行证明。集成者独立核对源码来源、可导入的对象、声明类型和传递公理。原暖树保持停机时的进度。

## 已执行的验证

| 工作线 | 验证方式 | 本轮回执 |
| --- | --- | --- |
| 恢复与依赖 | 从归档在空目录生成六个 Lake 工程，校对源码摘要、库的源码目录和相对路径；另测摘要损坏、复制中断和两个进程写同一目标 | 55 项覆盖、7 条本地包依赖通过。失败不会发布半成品。工程内源码导入扫描找到 SC175 4,352 个、seed 1 986 个、Fourier 1,034 个模块，三个集合缺项均为 0。外部锁包与完整算术构建另验。[恢复入口](../../../scripts/prepare_replay.py) |
| SC175 | 在独立工程复用逐项核对的前驱，具名构建 `Cell04_03.Part004`、`Part005`，用两个下游消费者重述原 bin 检查并审公理 | 构建分别用时 171.34、178.94 秒。两个消费者代表定理只依赖 `propext`。该 cell 的 12 个分片已有 6 个获验，连续窗口仍为 135/144。[构建与对象回执](sc175-cell04-03-parts004-005-parallel-20261205.json) |
| seed 1 | `Row454` 使用从已验同级行取得的固定导入映射重新编译，`Row455` 在私有 Lake 工程做具名构建。分别从对象导入后，再用原有的 `join` 合成 `Rows 454 456` | 分别用时 48.70、180.19 秒。两行和拼接检查通过三公理白名单。暖树 330 行，加本轮独立验过的两行，去重共 332/783 行，整块仍为 14/33。[行回执](seed1-parallel-rows-454-455-20261205.json) · [拼接消费者](../formalization/seed1-physical-20261205/verification/Rows454455.lean) |
| 串行集成 | 在第三个环境中同时导入两个工作区的产物，对四个原定理跑 `Lean.collectAxioms` | 首次成功用时 3.13 秒；整理成独立的本机复验目录后用时 2.98 秒。SC175 两项只用 `propext`，两行使用 `propext`、`Classical.choice`、`Quot.sound`。[联合检查源码](../formalization/ParallelLeafCheck.lean) |

两个原生编译进程在北京时间 20:52:54 至 20:55:14 同时可见，采样重叠至少 140 秒。两次逐进程抽样还看到两者 CPU 计数均有增长。长算术分片只跑了并行轮次。另取相同的两个下游消费者，各预热一次，同样配置下交替做三轮串行与并行。每轮两项均完成的墙钟时间为串行 4.085、3.993、4.420 秒，并行 2.700、2.779、2.852 秒。中位数 4.085 秒和 2.779 秒，短审计约 1.47 倍加速，含池与 scope 启动时间。

两个任务各向池申请 1 CPU、6 GiB。seed 1 的 systemd scope 实际限制了整个进程组。SC175 实测使用 `-j1 -M6144`，启动环境未提供 `XDG_RUNTIME_DIR`，因而只有池预留和 Lean 编译器级限制。下一轮在本机用户会话导出 `XDG_RUNTIME_DIR=/run/user/$(id -u)`，开工时检查实际 scope 的 `cpu.max`、`memory.max`。所有共用池的任务统一显式使用 4 CPU、24576 MiB。

恢复 Fourier 源码时，主库补入 `FourierSeedEnclosures.Group05..24`、`FourierTube.Group05..24` 和 `FourierSeedEnclosures.Whole`。这 41 份均逐字节匹配固定归档的 `replay-snapshot/uncommitted-oq/pursue__mub6-fourier-sc175-20261204` 与暖树实际使用的 OQ 依赖。另从同锁联合工程恢复 945 字节的 `MUB6Joint.Mixed.ChartDeterminant`。在主库环境中复验了行列式引理并通过三公理白名单。主库重新检查了 97 条原始记录的总表 `Whole.lean`（88.67 秒），并从 25 组模块导入 97 个 `valid` 声明，逐一审计传递公理（78.96 秒）。这里验的是已发布的仿射拟合数据，局部排除还需 SC175 根见证。[总表声明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Whole.lean) · [行列式引理](../formalization/joint/MUB6Joint/Mixed/ChartDeterminant.lean)

## 下一轮怎样分工

| 工作线 | 下一批可以直接认领的任务 | 合入条件和后续依赖 |
| --- | --- | --- |
| A · SC175 与 Fourier 97 | 接 `Cell04_03.Part006..011`，再建完整 `Cell04_03`。其余八个 cell 按完整坐标认领；同一 cell 的串行提示链留给同一工作区 | 144 个 `sub2_i_j` 齐后在 `KernelAtlas.SC175Replay.AllRootChecks` 验 `ReplayRoots.all_roots`。复核 `AllAtBars`、`StageFromAllRoots`、`FourPlacedFromAllRoots`，在 joint 将见证代入 97 行消费者并审公理。97 个局部排除随后还要接原图的匹配与 C1 字段。[25 组现有前提](fourier-97-groups-20261205.json) |
| B · seed 1 | 收齐 `Block432` 的 432–455 行。440、441、454、455 已有核验，余 20 行。随后按未完成的 24 行块领取任务 | 先验 `Rows.All`、`PhysicalColor.Six`，再在 geometry 验 `Stage`、`Exclusion`。这一支使用通用 `stage_from_ordered`，可与 A 并行。即使模块通过，仍须提供该种子自己的连续覆盖、边表与算子界。[剩余数学前提](../formalization/seed1-physical-20261205/sc175-upper-shared-geometry/KernelAtlas/Seed1Check/PhysicalPairs/Exclusion.lean) |
| C · 球面与图间转移 | 以 batch 47 的已验区间为基准，按发布索引去重领取下一批。当前 1,979/2,776 个方向球已验，余 797。另立转移清单，注明源球、球冠、目标球及 T0–T3 类型 | 每批分别验方向覆盖 `hcover` 和对应目标的 `htransfer`。边球也须单验。已有极球续跑回执的 Qatlib 锁是 `4e8ad0ff`，集成者需在目标锁重验实际导入。[方向覆盖清单](phase-atlas-polar-local-coverage.json) · [原锁](phase-atlas-polar-local-continuation.json) · [边界字段](../formalization/joint/MUB6Joint/Mixed/EdgeXAtlas.lean) |
| D · 2346 到 2711 | 在独立的 Group00 几何工程从 `QJacChannelData2346` 做单模块试跑，记录峰值与耗时，再续 179 项队列。与 C 轮用高内存槽 | 依次验 `RealBound`、`OriginalTransfer`、`WholeBall`，交付 2346 的 1 号球冠至 2711 的转移。追踪 `Cap2346AffineResidual.Complete` 的 169 个实际 Chunk 导入；历史审计数为 168，须逐名核对。[历史回执](cap2346-wholeball-20261205.json) |
| 集成 · 全局定理 | 固定一个 joint 写入者，每个里程碑在同一锁下重验实际消费者，维护 seed/edge 证书、C1、边界覆盖、转移、锚点和 Tao 的字段清单 | 最终用独立消费者直接要求无证书前提的 `IsGreatest {k : ℕ \| ∃ b : Fin k → Basis6, BasisMUBFamily b} 3`，且传递公理限于三项。现有 `greatest_of_covers` 显式接受六项输入。[全局入口](../formalization/joint/MUB6Joint/Mixed/Greatest.lean) · [现锁 Tao 回执](tao-orbit-exclusion-70cd56c9.json) |

起步同时开 A 和 B，每条 1 CPU、6 GiB。余量足够时给 C 或 D 一个 1 CPU、8 GiB 的试验槽，合计 3 CPU、20 GiB。剩下的 1 CPU、4 GiB 可用于短审计。如果一个聚合模块需要更多内存，等相应槽归还，再按实测重排。新工作树独占可写构建目录，涉及共同的 path 依赖也要检查实际写入路径。

## 如何复验

在准备好的对应工程中，把全限定模块名交给 Lake。下面从本次机器的仓根出发，沿保存的 SC175 工作区开始下一个分片。在其他机器替换这两个路径。

```bash
export XDG_RUNTIME_DIR="/run/user/$(id -u)"
LIGHT="$PWD/.replay/parallel-development-20261205/sc175-light-qa"
QENV="$HOME/.qatlas-lean-lib/tmp/oq-frame-hybrid-qml-generalization-tools/bin/qatlib-env"
target=KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part006
"$QENV" --project "$LIGHT" plan "$target"
"$QENV" --project "$LIGHT" run --no-prepare --jobs 1 --lean-threads 1 \
  --memory-budget 6GiB --local-pool-cpu 4 --local-pool-mib 24576 \
  --module-timeout 720 --stage-timeout 900 -- lake build "$target"
```

在保留的本机工作区，下一目标 `Part006` 的预检结果为 35 个 warm、1 个 cold、0 个 unresolved、0 个反向失效，获准本地运行。本轮停在预检。若其他目标的计划报许多 cold 或 unresolved，先确认目标所在包、前向源码和实际导入对象。本次 SC175 每次只交一个目标，两次计划均只剩 1 个 cold 模块。时间上限是单次诊断预算，超时后保留已完成的前驱并检查日志。

两个私有工程都定义 `KernelAtlas` 时，简单拼接 `LEAN_PATH` 会让先命中的同名目录遮住另一个目录。本次集成把实际用到的项目对象放入一个独立目录，核对唯一重名的 `KernelAtlas.SC175Replay.Numerics` 的 SHA-256 一致，并在导入后执行[联合检查](../formalization/ParallelLeafCheck.lean)。日常合入优先通过正确声明两个包的 geometry 工程复建。回执区分暖树、独立工作区和最终联合工程三个层次的进度。

本次机器上保留了可直接复验的隔离构建产物。在仓根执行以下命令即可重跑四项联合检查。

```bash
cd .replay/parallel-development-20261205/combined
LEAN_NUM_THREADS=1 lake --no-build lean ParallelLeafCheck.lean
```
