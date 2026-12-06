# MUB6 开发与验证指南

主仓用 Lean 4.35.0，Qatlib 和 Mathlib 取仓内 manifest 锁定的提交。主仓的默认目标验证完整正交基的最大元归约。SC175、种子物理图和图间转移各有自己的 Lake 工程。[工具链](../lean-toolchain) · [依赖锁](../lake-manifest.json) · [任务与进度](../README.md#并行开发计划) · [协作规则](../AGENTS.md)

## 选择运行入口

| 要验证的内容 | 运行目录 | 代表目标或消费者 |
| --- | --- | --- |
| 三基下界与最大元归约 | 主仓根目录 | `QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum` 和 [严格回归](../verification/QatlibOpenQuestionsTests/MUB6AtlasMaximumRegression.lean) |
| SC175 原始提示流和 cell | `sc175-light-qa` | `KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part007`，完整 cell 用 `KernelAtlas.X.SC175.Subslabs.Cell04_03` |
| seed 1 行算术与行块 | `sc175-pure-edge-arithmetic` | `KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block432` 和 [452–455 行的拼接检查](../pursuits/mub6/formalization/seed1-physical-20261205/verification/Rows452455.lean) |
| 连续覆盖或 seed 1 的 Stage C | `sc175-upper-shared-geometry` | `SC175Consumer.StageFromAllRoots` 或 `KernelAtlas.Seed1Check.PhysicalPairs.Exclusion` |
| 2346 球冠的几何转移 | `group00-geometry-qa` | `MUB6Joint.PilotBox.QJacChannelData2346`，最终消费者为 `MUB6Joint.PilotBox.Cap2346AffineResidual.WholeBall` |
| 四球、97 行与全局接口 | `sc175-upper-four-source-joint-70cd56c9` | `MUB6Joint.Mixed.FourPlacedFromAllRoots`、`MUB6Joint.Mixed.Coverage97FromRootChecks`，以及[全局装配声明](../pursuits/mub6/formalization/joint/MUB6Joint/Mixed/Greatest.lean) |

## 新开发线的工作树与重放源码

每位开发者从同一受测提交创建自己的工作树。下面以一条尚未建立的 SC175 开发分支为例。在原检出执行第一段，后续准备命令从新工作树运行。首次克隆的远端地址为 `git@github.com:quantum-atlas-ai/NoFourMUBLean.git`。

```bash
git worktree add -b mub6/sc175-cell04-03 ../NoFourMUBLean-sc175 HEAD
cd ../NoFourMUBLean-sc175
git rev-parse HEAD
cat lean-toolchain
```

归档工作树供各线只读复用。首次准备时获取固定归档并创建该目录。若已经有这份归档的工作树，直接用其路径运行准备脚本。

```bash
git fetch origin archive/replay-20261205:refs/remotes/origin/archive/replay-20261205
git worktree add --detach ../NoFourMUBLean-replay 65c4c3ee7c3ae46cdf1a36ce029b23327de5660f
```

```bash
python3 -B scripts/prepare_replay.py ../NoFourMUBLean-replay
```

脚本在当前工作树的 `.replay/work/` 准备六个源码工程，核对覆盖文件摘要，将 OQ 路径依赖重定位到当前主仓，然后输出 joint 路径。脚本要求目标目录尚未存在。已准备好的工程可直接复用，需要重新准备时用 `--output` 指定新目录。准备成功只说明源码与路径就绪，具名目标仍须由 Lake 构建。每条线都要核对本地依赖的写入位置，包括 joint 间接引用的 geometry 和 arithmetic。[准备脚本](../scripts/prepare_replay.py)

## 共享池上的一次分片验证

以下为 Bash 命令，从开发工作树的仓根开始。将 `QENV` 指向本机安装的可执行文件。下方默认值适用于进行并行试验的研究机。新工作树使用刚恢复的完整源码。如果在试验机接着计算，可把 `LIGHT` 指向保留了已验前驱的 `$PWD/.replay/flexgate-development-20261205/sc175-light-qa`。

```bash
QENV="${QENV:-$HOME/.qatlas-lean-lib/tmp/oq-frame-hybrid-qml-generalization-tools/bin/qatlib-env}"
export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}"
LIGHT="$PWD/.replay/work/sc175-light-qa"
target=KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part007
budget=(--jobs 1 --lean-threads 1 --memory-budget 6GiB
        --local-pool-cpu 4 --local-pool-mib 24576)
"$QENV" --project "$LIGHT" plan "${budget[@]}" "$target"
```

检查 `mode`、`cold_or_rebuild_modules`、`reverse_invalidated_modules`、`unresolved_imports` 和 `dependency_lock_mismatches`。同一目标在试验机保留的工作区得到 36 个 warm、1 个 cold、0 个未解析导入。新工作区的数字取决于该处已有的输入。确认依赖和预算后运行具名构建。以下 `--no-prepare` 适用于依赖已准备好的工作区，首次准备依赖时省去该选项。

```bash
"$QENV" --project "$LIGHT" run --no-prepare "${budget[@]}" \
  --module-timeout 720 --stage-timeout 900 -- lake build "$target"
```

在使用 systemd 用户 scope 的机器上，开工时从实际 Lean PID 的 `/proc/<pid>/cgroup` 找到对应目录，在 `/sys/fs/cgroup` 下读 `cpu.max`、`memory.max`。这两个值用来确认进程组受到的硬限额。池租约及 Lean 的 `-j1`、`-M6144` 分别记入回执。

## 复验与交接

**主仓回归。** 使用独立开发机时，在仓根运行下面两条命令。第二条要求导入已就绪，并重新检查回归文件里的类型与公理。共享研究机上把相应的 `lake` 命令放在上一节 `qatlib-env --project . run` 的资源参数与 `--` 之后。[回归源码](../verification/QatlibOpenQuestionsTests/MUB6AtlasMaximumRegression.lean)

```bash
lake build QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
lake --no-build lean verification/QatlibOpenQuestionsTests/MUB6AtlasMaximumRegression.lean
```

**跨工程复验。** 集成者在声明了实际依赖的工程导入各线的模块。试验机还保留了一个独立构建目录，可从仓根直接复验 SC175 的两个分片和 seed 1 的两行。该目录位于 Git 忽略的 `.replay/`，新检出可从源码工程重新构建相应目标再运行同一消费者。[联合检查源码](../pursuits/mub6/formalization/ParallelLeafCheck.lean)

```bash
(cd .replay/parallel-development-20261205/combined && \
  LEAN_NUM_THREADS=1 lake --no-build lean ParallelLeafCheck.lean)
```

本轮 FlexGate 的两个新消费者也可从保存的独立工程联合复验。集成目录包含经摘要核对的项目对象，Mathlib 等其余依赖取自本轮 seed 1 的私有构建目录。[模型分工、对象摘要与公理回执](../pursuits/mub6/notes/flexgate-parallel-20261205.json)

```bash
(cd .replay/flexgate-development-20261205/integration && \
  LEAN_PATH="$PWD/../seed1/.lake/build/lib/lean" LEAN_NUM_THREADS=1 lake --no-build lean JointCheck.lean)
```

**核对两类研究记录。** 在仓根运行第一条可按原索引重算方向覆盖，单列种子缺口与边球。第二条比较指定参考工程和恢复工程的 2346 前向源码。参考目录缺失时退出 2，待比工程有缺失或不同源码时退出 1，所有参考源码相同时退出 0。两项检查的证据范围分别是批次回执和源码摘要。[方向覆盖工具](../pursuits/mub6/experiments/check_polar_local_coverage.py) · [2346 依赖工具](../pursuits/mub6/experiments/check_cap2346_closure.py)

```bash
python3 -B pursuits/mub6/experiments/check_polar_local_coverage.py
reference="$HOME/.qatlas-lean-lib/tmp/mub6-replay-1946-dec03/group00-geometry-qa"
restored=".replay/flexgate-development-20261205/recovered-work/group00-geometry-qa"
python3 -B pursuits/mub6/experiments/check_cap2346_closure.py "$reference" "$restored"
```

**SC175 联合根装配。** 139 个原始有限根已在同一 3416 模块的依赖闭包内完成 `Partial139.all_roots_of_remaining`，其五项显式前提不得省略。新增独立 `Cell10_03Audit` 后共有 140/144 有限根，仍待四根及最终联合消费，连续覆盖仍为历史 135/144。下一步先验 `Cell07_08`。见[联合回执](../pursuits/mub6/notes/sc175-partial139-kernel-20261205.json)及[新根回执](../pursuits/mub6/notes/sc175-cell10-03-kernel-20261205.json)。

**seed 1 连续覆盖的独立队列。** 96-bit 的有限窗口与物理行表分别构建。历史对象已有 50 个窗口通过独立导入和公理白名单，原先余下 94 个窗口的生成输入与仓内压缩清单逐项一致，源码已归档。先验每窗的 12 个第三根分片和具名 `checked`，再拼 12×12 的全窗见证。在物理输入的 Numerics 对象上独立重新编译三份纯数据模块之后，`cfg`、`tcfg2`、`t2cfg` 和 783 个标签的定义等式已通过内核，四项均无公理。[等式回执](../pursuits/mub6/notes/seed1-precision96-physical-input-bridge-20261205.json)。其中已经有 64 个新窗口在物理输入兼容的纯数据对象上重编译通过，去重累计 114/144。[兼容窗口回执](../pursuits/mub6/notes/seed1-precision96-compatible-windows-kernel-20261205.json)。全部 783 个索引标签的成员关系已完成纯算术核验，另有 85 个切向参数的字面量命题通过内核，尚待接入解析定义。[具名核验回执](../pursuits/mub6/notes/seed1-literal-params-labels-kernel-20261205.json)。下一步完成表参数及几何绑定；历史窗口亦须在同一依赖闭包复验，并最终验连续覆盖。不要用 SC175 的覆盖对象替代。[已验窗口回执](../pursuits/mub6/notes/seed1-precision96-50-windows-kernel-20261205.json) · [待验源码清单](../pursuits/mub6/notes/seed1-precision96-remaining-sources-20261205.json) · [审计消费者](../pursuits/mub6/formalization/seed1-physical-20261205/verification/Precision96WindowsAudit.lean)

**普通种子流水线。** 不把 seed 1 的 783 个标签与 2⁶⁵ 框架分母硬编码进后续种子。通用逐种子生成器从固定发布索引、捕获 trace 摘要及精确二进位数据生成窗口；seed 1 的 (0,0) 回归已逐项匹配 3,431 个提示及 T2Data 的原始摘要。原序 seed 2 已完成源 Stage C 数值捕获，20,728 个终止格和 757 个标签，首个 96-bit 窗口已通过 12 个第三根分片及组装核验，余下 143 个仍待重放。[首窗内核回执](../pursuits/mub6/notes/seed2-window0000-kernel-20261205.json)。[生成器](../pursuits/mub6/experiments/replay_seed_stagec_precision.py) · [复现回执](../pursuits/mub6/notes/seed-stagec-generic-generator-regression-20261205.json) · [seed 2 预检](../pursuits/mub6/notes/seed2-stagec-preflight-20261205.json)。仿射管复用仅作数值筛选；种子 0/1 的简单同排列筛选没有发现完整管包含候选，不能替代其它种子的 Stage C。[筛选结果](../pursuits/mub6/notes/seed-affine-reuse-screen-20261205.json)

**登记结果。** 一次交付可以是 `Part005`、一段行区间，或装配完整的边界转移。回执写清真实覆盖范围、声明仍接受的参数，以及消费它的下一层模块。独立工作区的首验与目标锁下的联合复验分别登记。在 README 更新进度时按原始索引去重。[SC175 回执示例](../pursuits/mub6/notes/sc175-cell04-03-parts004-005-parallel-20261205.json) · [seed 1 回执示例](../pursuits/mub6/notes/seed1-parallel-rows-454-455-20261205.json)

## 常见故障

| 现象 | 排查方法 |
| --- | --- |
| 规划器报告数千个 cold 或未解析导入 | 检查运行目录、库的 `srcDir`、本地路径依赖与锁。沿目标的前向 import 找到首个缺失前驱并单验。规划器还会计入反向影响，仅调高 `--max-cold-modules` 无法修复路径问题。 |
| 目录只有 `.ilean` 或两边单验通过、联合导入失败 | 主仓启用 Lake 产物缓存并配置 `restoreAllArtifacts = false`。用 `lake --no-build lean` 验实际导入，记录解析到的对象。两个目录都提供 `KernelAtlas` 时，核对重名对象摘要，从明确的包依赖装配，避免用 `LEAN_PATH` 的排列顺序选择证明。 |
| 构建长时间无输出或收到 SIGKILL | 同时看编译线程 CPU 增量、磁盘 I/O、同目录写入者和池租约。记录 PID、时间、退出状态、cgroup 的 `memory.events` 变化，并对照内核及 systemd-oomd 日志。仅凭 `futex` 或空日志不足以判定死锁或 OOM。 |

**普通种子物理行生成。** `capture_seed_physical_rows.py` 仅以发布的精确直接判据或成功 joint 检查删边，未知边全部保留；`emit_seed_physical_rows.py` 固定原标签索引、数据 SHA 和每行见证，部分输入将未知的上三角项补为保留边，不生成 `Rows.All`。只有全行才允许 `--color` 生成颜色覆盖和 Stage 源码，仍须内核审计。FlexGate 分离的颜色生成入口已在 Seed 1 的 126 个模块上通过逐字节回归；三条原物理行也复现了原源码。[生成回归](../pursuits/mub6/notes/generic-physical-row-emitter-regression-20261205.json)。

**逐种子半径义务。** `emit_seed_published_radii.py` 使用固定 atlas 及切向范数清单，逐条检查精确 Gram 界并生成四项弧度到周期半径比较。Seed 1 的原四项有理数与适配源码已逐字节回归；Seed 2 新源码尚待内核。见[生成回执](../pursuits/mub6/notes/seed-published-radii-generation-20261205.json)。

**全域闭合集候选。** 新的 `check_atlas_edge_closure.py` 精确检查所有实际球冠（不计未用 transfer）的目标图；以 Fourier edge 为初始节点，最小闭合集含 2,757 个保留原编号的 seed。候选可免去 18 个不可达 seed 的 259 个球冠（其中 121 个 T3）。后续对每个保留球冠核验目标 subtype 的成员关系以及完整物理 `htransfer`、`hcover`；独立 Tao 路线和最终最大值验收无变化。[闭合集分析](../pursuits/mub6/notes/atlas-edge-closure-screen-20261205.json)。

**独立物理行与完整图绑定。** 通用 `Independent.RowCert` 的有理判定不依赖整张邻接图；`Independent.ordered_of_rows` 仅要求最终图双向的四项 bit 与原行一致。通用迁移及 Seed 2 的 0、756 两行已在内核通过，包含 758 个升序对；全图可后续独立装配。见[具名迁移](../pursuits/mub6/notes/seed2-independent-rows-kernel-20261205.json)。另对保留 161 条 T3 cap 逐一尝试删除，每条都有精确有理外点，故不以单纯删 cap 代替真实转移；[外点回执](../pursuits/mub6/notes/atlas-selected-t3-no-drop-20261205.json)。

**解析参数与直接独立行。** 物理输入上的 `ordinary_parameters` 与 `tangent_parameters` 已实际通过内核，下一层合并中心表、算子和半径验证，以摊销 9,081 模块的导入开销。[参数回执](../pursuits/mub6/notes/seed1-analytic-parameters-kernel-20261205.json)。新的 `emit_seed_independent_rows.py` 只追加原始行，不改变以前行的源码或导入；只有全行齐备才生成完整图绑定与颜色候选。两个实际 Seed2 行的追加回归通过，直接生成的行与最终装配仍需内核验收。[生成回执](../pursuits/mub6/notes/independent-row-emitter-append-regression-20261205.json)。

**增量 header 实验（不准用于验收）。** Lean 4.35 原生实验性 `--incr-header-save` 保存成功，普通编译通过，但 `--incr-load` 实际退出 139，没有目标对象；暂不采纳。以普通 Lean 的批内多声明方式分摊导入开销。[实际对照回执](../pursuits/mub6/notes/lean-incremental-header-pilot-20261206.json)。

**12 月 6 日续跑。** SC175 `Cell07_08` 完整有限根独立验收，累计 141/144；下一 cell 的大提示文件发生内核内存错误，按不变声明的连续 digit blocks 拆为四个模块后重跑，已通过原 Part025。直接独立行生成的 Seed 2 第 756 行已通过内核，实际导入不含 Graph / OrderedRows。[直接行回执](../pursuits/mub6/notes/seed2-direct-independent-row756-kernel-20261206.json)。

**普通种子 C1 中心批。** 已找到全部 2,775 个原始中心的固定 gzip 见证，`emit_original_center_batch.py` 按原行 SHA 与原生成 Lean 源 SHA 双重绑定，复用同一重依赖头批量生成具名水平/垂直根和物理中心消费者。首批原编号 [2,4) 已完成六个具名根/物理中心的独立导入审计，Seed 2 原始整球标量检查也通过；两侧根见证与固定中心归档逐值一致。`capture_seed_c1_bundle.py` 在同一次发布程序整球运行中保留标量、切架/二阶、完成矩阵和矩形 Jacobian 提案，区分标量检查、中心存在和实际闭球 C1 字段。

**Seed 1 发布几何已闭合其条件接口。** `TableOperatorRadii` 与 `cover_at_published` 实际通过内核，后者只有原 144 个有限窗口检查的显式前提。已准备 `AllWindows` 的全坐标消费者（只接受全部物理输入兼容的对象），以及基于实际颜色证书和有序边检查的条件排除装配。[发布半径消费者](../pursuits/mub6/notes/seed1-cover-at-published-kernel-20261206.json)。

**Seed 2 的 C1 数值子链。** 从原发布见证包重放出的 Gram 左逆、强制完成的残差和逆界、存储 Jacobian 的短量/角度/参考矩阵/左乘子共十个具名定理均已通过 Lean 内核和独立导入公理审计（构建 103.19 秒，复验 22.83 秒）。其中 enclosed_gram 和 forced_in_box 接受真实矩阵邻域输入；与中心、导数和整球连续延拓的连接尚待补齐，不能计为完整 C1。[数值子链回执](../pursuits/mub6/notes/seed2-c1-numeric-kernel-20261206.json)。

**Seed 1 排除消费者已验。** 原实际排名颜色图的 noTwo 及在四项发布半径下的排除定理已通过严格内核；前者无证书前提，后者只需原始 hsubs 和 hed（全窗与全物理边表），不再留下解析半径或算子条件。[实际排除回执](../pursuits/mub6/notes/seed1-excludes-with-witnesses-kernel-20261206.json)。

**通用 C1 消费链已推进。** 任意闭球上严格判别式正性和中心双符号可以确定整球物理代表；任意相位图的连续性、源仿射角、参数范数及原 Frobenius 误差转换也已验收。正向原始 C1 字段可由整球有符号相位见证直接推出。下一阶段需要真实严格性、导数及整球解析见证，不得将通用引理误登记为任何额外完整种子的 C1。[通用 C1](../pursuits/mub6/notes/generic-seed-c1-signed-phase-kernel-20261206.json) · [符号及坐标转换](../pursuits/mub6/notes/generic-physical-signs-and-chart-bridge-kernel-20261206.json)。

**Cap2346 QJac 续跑。** Row3Block2 的原四项 mass3_8…mass3_11 已按原条目检查重新分片、合并，四个原命题全部通过具名公理审计。完整前向队列已有 49/169 个生成模块对象；仍不得计作整球转移。[第 3 行块回执](../pursuits/mub6/notes/cap2346-qjac-row3block2-kernel-20261206.json)。

**通用 C1 正常图与严格性。** 实际联合导入符号、误差和 C1 模块后，任意连续物理相位族及正常图输出均可推出原始正向 C1 字段，仍需真实整球严格性、中心符号与解析图。[正常图联合消费者](../pursuits/mub6/notes/generic-c1-from-enclosure-kernel-20261206.json)。通用四分网格严格性引理、任意左逆及真实切向残差下的切向误差界也已通过内核。[严格性与切向回执](../pursuits/mub6/notes/generic-strict-cube-and-tangent-kernel-20261206.json)。Seed 2 实际四维仿射立方体 256 个格的原数值有理低界均严格为正，最小下界约 25.4；仍须将真实中心三角函数界及 256 格证明绑定到 Lean，预检不能代替内核。[Seed 2 严格性预检](../pursuits/mub6/notes/seed2-affine-strictness-preflight-20261206.json)。

**真实物理芽与精确源数据。** Seed 2、3 的左右有向实解析根和同一真实 Hadamard 完成的局部物理芽已通过内核；任意原仿射坐标框架均可调用。Seed 2 原发布 theta、Mth、P、U、r、n 均直接从锁定压缩证书提取，theta、P、r、n 与已验数据的四个等式、正半径和法向 frameBound 的实界也已验。[物理芽与源输入回执](../pursuits/mub6/notes/seed2-3-physical-germs-and-seed2-source-data-kernel-20261206.json)。整球 C1 尚需实际中心相位误差、切向和高阶导数证书。

**整球支配试验。** 对原 T0 边的 12,391 个不同源-目标-winding 组，用整单位球的 S-lemma/正 LDL 证书筛选严格包含，尚无数值候选。本筛选不是“不可能”的数学证明，也没有改变全局选种子集合。[数值筛选回执](../pursuits/mub6/notes/seed-whole-ball-dominance-t0-screen-20261206.json)。

**Cap2346 QJac 完整子链。** 原 64 项 mass 均已验证，实际原 weighted QJac operator_bound 通过内核（59/169 生成模块对象），后续 Frobenius 合成仍在独立队列中。[QJac 完整回执](../pursuits/mub6/notes/cap2346-weighted-qjac-kernel-20261206.json)。不得将其登记为原 Cap2346 整球转移。

**SC175 根 142/144。** Cell00_09 的有限根原定理及独立实际导入已完成；共有 61 个 cell 专用模块、17 个声明不变的分割覆盖项通过摘要核对后合入。[完整根回执](../pursuits/mub6/notes/sc175-cell00-09-kernel-20261206.json)。余下 Cell00_11 原锁已开始构建，Cell05_02 的私有工程提前准备。仍须把全部有限根绑定连续覆盖和 Fourier 97 排除。

**Seed 2 整球严格性与中心。** 256 个格及四个原三角函数证书均通过内核，严格性在原 ellipsoid 的所有点成立。[strict_at 回执](../pursuits/mub6/notes/seed2-whole-ellipsoid-strict-kernel-20261206.json)。真实中心完整相位、双符号、中心相位误差 1/7500、真实 Gram 左逆和算子范数 7/4、精确参考 LDL，以及保留原 radius/budget 的标量 gap 扩充均已验收。[中心与真实逆回执](../pursuits/mub6/notes/seed2-center-gauge-physical-inverse-kernel-20261206.json)。切向、高阶导数以及正常图的真实整球输入仍待检验。

**整球支配复核。** 扩大到全部原种子对的最近 winding 中心筛选，1,192 对进入后续数值检查，仍无严格整球支配候选。不据此宣称不存在其他重选覆盖或几何支配。[筛选回执](../pursuits/mub6/notes/seed-whole-ball-dominance-allpairs-screen-20261206.json)。

**Cap2346。** 原 cubic Frobenius operator_bound 的唯一整数 cast 等式用反身性补齐并内核通过，生成对象 60/169。[修复回执](../pursuits/mub6/notes/cap2346-frobenius-cubic-operator-kernel-20261206.json)。

**Seed 1 物理行 400/783。** Block384（384–407）全部 24 行及独立具名导入审计已通过，整块累计 17/33。[Block384 回执](../pursuits/mub6/notes/seed1-block384-complete-20261206.json)。释放的构建资源已转入 SC175 的 Cell05_02；行块和窗口仍按各自依赖闭包复验。

**Seed 2 导数精确预检（非内核结论）。** 切向真实误差预算候选为 1/4000；法向 Hessian 提议算子上界 259/200，残差上界 205/10⁶，真实二阶预算候选 651/500。另有 4×4 切向 Gram 上界的正 LDL（提议算子界 1000001/1000000）。已准备整数清分母的候选证明；仍须逐项绑定真实物理对象、完成 Lean 构建及独立公理审计。[切向预检](../pursuits/mub6/notes/seed2-tangent-exact-preflight-20261206.json) · [Hessian 预检](../pursuits/mub6/notes/seed2-hessian-exact-preflight-20261206.json) · [切向谱预检](../pursuits/mub6/notes/seed2-tangent-spectral-preflight-20261206.json)。

**Cap2346 三阶绑定的条件消费者。** 原单块绑定失败后，把通道、投影区间相等式分片。已核验 `interval_of_checks` 与 `jet_bound_of_checks`（只含标准三公理）；尚须全部有限检查及原声明联合验收，不更新原队列 60/169 计数。[条件证明回执](../pursuits/mub6/notes/cap2346-cubic-conditional-binding-kernel-20261206.json)。

**通用二阶及切向算子、扩充标量预算。** 源模块中通用真实二次修正、Frobenius 向量界、二阶差分、PSD 谱上界及切向扰动算子界都已通过内核。新的 Seed2 标量预算保留原外部半径与相位误差上界，允许内部法向半径 1/500；`relaxed_budget_passes` 通过。独立联合导入审计亦已通过（含外部半径与预算等式）；实际 Seed 2 导数绑定待完成，不宣称 C1。[通用界回执](../pursuits/mub6/notes/generic-quadratic-and-tangent-operator-kernel-20261206.json) · [扩充标量预算回执](../pursuits/mub6/notes/seed2-relaxed-budget-kernel-20261206.json)。

**Seed 2 整数切向与直接 Jacobian 路线。** 144 项原切向等式、整表残差整数界及有理数 gap/残差定理已在各定义模块通过；真实物理切向消费者仍在核验。通用四阶 120、五阶 600 的符号无关公式亦通过模块公理检查。独立联合导入及全部 11 个具名声明审计通过。[算术与高阶公式回执](../pursuits/mub6/notes/seed2-tangent-arithmetic-generic-higher-jets-kernel-20261206.json)。新路线使用原参考矩阵的强 LDL（下奇异值 77/100；原区间扰动保留 1/512），候选真实左逆界 7/5。这样可用直接导数界 49/10、内部法向半径 27/10000，避免分别复建五项 Jacobian Taylor 常数；原外半径与相位误差预算不变。原数值的 30×64 三阶张量直接整数化，预检每项区间误差 <1/40000、Gram 缺陷 <1/100000，拟用 323/100 的谱上界及真实方向修正得 t3≤47/10。四、五阶拟用 92、450。全部新强预算仍须内核结合真实对象，不视为已证 C1。[直接路线预检](../pursuits/mub6/notes/seed2-direct-rate-preflight-20261206.json) · [三阶原始张量预检](../pursuits/mub6/notes/seed2-raw-cubic-preflight-20261206.json)。

**SC175 根 143/144。** Cell00_11 原有限根、独立导入和公理审计均通过，共 59 个 cell 模块、20 个声明保持的分割覆盖项合入。[完整根回执](../pursuits/mub6/notes/sc175-cell00-11-kernel-20261206.json)。只剩 Cell05_02；已自动将释放的构建资源交给 Seed 1 兼容窗口队列。连续覆盖及 97 个 Fourier 局部排除的全根输入仍须联合验收。

**Cap2346 完整三阶绑定（源工程通过）。** 六组全部 1920 个通道等式、五组全部 1344 个投影等式及原声明 `interval`、`jet_bound` 已通过内核，公理检查仅含标准三公理。独立导入审计亦通过（实际消费者 audited_interval、audited_jet_bound）；原四阶后续模块继续构建。[完整三阶源模块回执](../pursuits/mub6/notes/cap2346-cubic-complete-binding-kernel-20261206.json)。

**Seed 1 窗口续跑。** 兼容闭包中新增 3 个有限窗口并完成各自实际导入审计，新增累计 67、去重累计 117/144；历史 50 个仍需在兼容闭包中迁移。[兼容窗口回执](../pursuits/mub6/notes/seed1-precision96-compatible-windows-kernel-20261205.json)。

**通用 Direct C1 算术框架。** [生成器](../pursuits/mub6/experiments/preflight_seed_c1_direct.py) 从原 atlas、冻结基及原 C1 bundle 生成任意 seed 的整数矩阵、精确 LDL、切向/二阶残差、30×64 原始三阶投影前张量和直接收缩预算；[独立检查器](../pursuits/mub6/experiments/verify_seed_c1_direct_packet.py) 不依赖 NumPy 或生成器，重新计算所有有理数等式、误差和标量判据。Seed0、2 的两种网格共四份 packet 均通过精确源绑定复验；粗网格下 seed0 标量不通过，紧网格（1/4096）下 seed0、2 均通过候选标量，分别得到左逆上界 133/100 与 131/100。三种故意损坏互相独立地被拒绝（原始三阶数、LDL、passes 标志）。这是可复用的数值预检，不等于实际物理 C1。[回执与归档 packet](../pursuits/mub6/notes/generic-c1-direct-packet-regression-20261206.json)。Seed2 的原半径不变的直接预算、紧矩形 630 项精确整数转有理不等式、通用四阶 92 与五阶 450 已在源模块内核检查通过；真实矩形及独立审计仍需完成。[内核局部回执](../pursuits/mub6/notes/seed2-direct-budget-box-arithmetic-kernel-20261206.json)。

**Seed 1 窗口增量。** 兼容闭包累计 71 个新窗口（去重 121/144），历史迁移 0/50。

**通用 Direct C1 内核推进。** 两项 FlexGate Kimi k3.1-pro 交付的通用谱缺陷上界和矩形 Jacobian 定理经小幅证明修补后实际通过 Lean；通用直接 Jacobian 估计及原始 Seed2 切向提议矩阵的精确定义等式也通过源模块验收。独立联合审计待完成。[具名源回执](../pursuits/mub6/notes/generic-direct-analytic-tangent-binding-kernel-20261206.json)。四阶 Cap2346 的 21 行整数质量求和由原来高内存的一次化简改成抽象函数等式运输；原质量、原算子范数不变，两具名源模块均通过。[回执](../pursuits/mub6/notes/cap2346-frobenius-quartic-kernel-20261206.json)。四阶完整区间绑定按 2 行分片队列构建。

**Seed 1 兼容窗口最新累计 124/144。** 其中 74 个新窗口兼容实际物理闭包，历史迁移 0/50。

**下一批可并行的普通 seed。** 新增 [区间批处理入口](../pursuits/mub6/experiments/batch_seed_c1_direct.py)，按半开原索引区间认领、保留各 seed 的原 C1 bundle、紧网格 packet、独立精确数值验证回执；已有回执按输出 SHA 复验后续跑，失败 seed 不计入覆盖。首批 seed 3–8 已全部完成原始捕获、精确 packet 生成及独立检查，仅 6、8 通过直接标量；3、4、5、7 的自映射余量为负，转向强投影 Taylor 证书（不改变发布半径与误差预算）。[批量回执](../pursuits/mub6/notes/seed3-8-direct-c1-batch-regression-20261206.json)。候选标量失败和算术验证失败分别记录；算术成功仍不等同于 Lean 物理整球定理。并行模型承担原点投影导数消去与射线到闭球残差传递两个通用解析接口，独立工作目录、只读输入，模型不直接写 joint 或执行重构建。

**SC175 有限根 144/144 完成。** Cell05_02 的原 sub2_5_2 与独立具名消费者均仅依赖 propext；93 个专用模块与 57 个声明不变分割覆盖项已核对源与对象 SHA 后合入，连续覆盖及 Fourier 97 的全根消费者正联合验证。[回执](../pursuits/mub6/notes/sc175-cell05-02-kernel-20261206.json)。

**联合内核检查。** 144 个原有限根已在一个实际导入闭包中证明 ReplayRoots.all_roots，公理仅 propext；25 组 97 个 enclosure 的整体索引、数量与中心实数界也通过内核。接续实际置放及排除消费者。[全根回执](../pursuits/mub6/notes/sc175-all-roots-kernel-20261206.json) · [97 enclosure 整体回执](../pursuits/mub6/notes/fourier97-whole-enclosures-kernel-20261206.json)。

**通用原点与射线证明内核推进。** GLM-5.3 的投影导数原点消去修正为原物理负 Hessian 权重；Kimi 的射线残差证明加入整球统一半径，均通过 Lean 及公理检查。另有通用切向算术运输、真正原点矩阵消去、下奇异值证书、Seed2 真实 1/4096 Jacobian 盒、真实左逆范数 131/100；实际物理切向及 Hessian 继续验证。[具名回执](../pursuits/mub6/notes/generic-jet-cancellation-ray-lower-kernel-20261206.json)。

**普通 seed 强投影路线。** 新增 [投影候选生成器](../pursuits/mub6/experiments/preflight_seed_c1_projected.py) 与 [独立精确检查器](../pursuits/mub6/experiments/verify_seed_c1_projected_packet.py)。保留原半径、误差预算、直接 Jacobian 率和第五阶界，只优化三阶、四阶投影张量；原真实左逆与有理提议的误差由正交余项及矩形 Jacobian Frobenius 误差控制。候选待实际数值回归与 Lean 绑定，不计为 C1。

**强投影候选恢复六个普通 seed。** Seed3–8 的全部新 packet 独立精确算术复验通过，保留原半径、误差预算、方向界、全局 Jacobian 率和五阶界，仅优化三/四阶；原失败的 Seed3、4、5、7 全部恢复严格标量余量。Seed3 t3=3.27、t4=4.73；Seed4 t3=2.79、t4=3.92。仍需真正的物理矩阵与 Lean 传递证明。[回执](../pursuits/mub6/notes/seed3-8-projected-c1-regression-20261206.json)。

**T0 共享证书内核回归。** 原 21 条再验收并新增 1150–1152 的 6 条无绕数 T0，统一的 Row.Check → Valid/NamesCap 定理及两批真实消费者通过。21 条旧多模块总计约 72.61 秒（含独立审计与物理帽绑定），新共享模块 11.16 秒、批量证明 30.56 秒；源码由 302209 字节降为 211102 字节（不计可复用模块）。[回执](../pursuits/mub6/notes/compact-t0-1145-1153-kernel-20261206.json)。

**真实投影解析传递。** 通用的舍入左逆误差（利用实际列空间正交余项）、投影矩阵算子上界、三阶与四阶方向扰动、任意实际左逆界的直接 normal tube Jacobian，以及物理原坐标的射线等式已在独立私有树验收。Seed2 切向的 stored_gap 与 residual_gap 经显式 Rat.cast 传递和实际两叶源检查完成（旧整体定义化简内存超限）。[独立回执](../pursuits/mub6/notes/generic-projected-transport-and-tangent-leaves-kernel-20261206.json)。

**SC175 发布半径连续排除完成。** all_at_original_bars、checked_stage、checked_quartet_exclusion 在精确全根与原物理几何闭包中通过实际 Lean，三者传递公理均仅标准三项。4 GiB 加载出现 I/O 抖动，8 GiB 资源核验成功，实测峰值 7,802,136 KiB、480.79 秒。97 行实际置放使用同样的 8 GiB 槽继续。[连续排除回执](../pursuits/mub6/notes/sc175-full-continuous-stage-exclusion-kernel-20261206.json)。

**97 个 Fourier 球的局部排除。** 已用精确的全根对象导入 `Coverage97FromAllRoots.excludes_affine_all`（所有原始球，不再接受有限根假设）；原行字面量、顺序和索引保持，分组仅改变证明装配。三个模块真实运行约 388.64、9.78、57.91 秒，均通过标准公理审计。全局 `greatest` 仍有实际 C1、其他 seed、双类边界覆盖及 Tao 假设。[回执](../pursuits/mub6/notes/fourier97-placement-and-affine-exclusion-kernel-20261206.json)。

**Seed 2 实际切向与通用证书。** 已验 `true_tangent_proposal_error`、`true_tangent_error`、`source_tangent_on_ball`；对具体矩阵抽象化后证明应用避免了昂贵定义归约。通用物理全闭球残差、任意有限维谱算子和圆整 Gram 证书亦通过内核。下一项为真实二次修正、三四阶射线及 C1 整球绑定。[回执](../pursuits/mub6/notes/generic-physical-residual-rounded-gram-and-seed2-proposal-kernel-20261206.json)。

**圆整 T0。** 原 27 条回归和 19 条新增共 46 条原始索引无绕数球冠（源 1145–1160）经统一近似 Gram 有理误差证书通过内核，不改变原半径。仅为原始有理几何的具名检查，物理源/目标球类型同一性仍待证明。[回执](../pursuits/mub6/notes/rounded-t0-1145-1161-kernel-20261206.json)。

**Seed 1 精确窗口拆分。** Window0604 原 Part03 在 6 GiB 超出内存；按第四根划分的 12 段原 4073 个 hint 精确拼接不变，实际重新编译 27 个模块并独立审计原 `checked`（仅 propext）。去重窗口 138/144，其中新物理输入兼容 88 个，历史 50 个待迁移；用实际 setup/source/object 摘要保存每模块断点。[回执](../pursuits/mub6/notes/seed1-window0604-split-kernel-20261206.json)。

**Seed 1 Window1107 与列表 Gram。** Window1107 原窗口具名独立导入仅依赖 propext，目前 139/144 去重、89 个物理输入兼容窗口。通用 `ListCertificate.checked` 已实际内核验证（8.21 秒、峰值 1646516 KiB），将精确列表内积的有理检查运输到原 Gram 算子定理；正在重放同一 Seed 3 packet 的 30×256 算术，尚未计入实际矩阵完成数。[窗口](../pursuits/mub6/notes/seed1-window1107-kernel-20261206.json) · [通用运输](../pursuits/mub6/notes/rounded-gram-list-transport-kernel-20261206.json)。

**Seed2 真实二次修正。** 四个模块（数值表与证明拆分、实际二次残差、真实二次张量）均实际内核验收，`true_source_hessian` 和真实张量作用已通过标准公理审计；原外半径不变。下一步为真实三阶射线及四阶余项，将与已验通用物理残差和收缩预算连接。[二次回执](../pursuits/mub6/notes/seed2-true-quadratic-kernel-20261206.json)。Window0504 独立导入仅 propext，有限窗口 140/144，其中 90 个当前物理兼容。[窗口](../pursuits/mub6/notes/seed1-window0504-kernel-20261206.json)。

**列表 Gram 实测。** Seed 3 的 30×256 原始四阶矩阵、两个左逆矩阵及投影三阶已内核通过。原大四阶检查运行 625.81 秒后主动终止，无完整产物；保持数字逐项不变的列表法实际 304.29 秒完成、峰值 2136016 KiB，标准三公理。投影四阶及物理绑定尚待。[四矩阵回执](../pursuits/mub6/notes/seed3-list-gram-partial-kernel-20261206.json)。Window0900 也已独立审计，目前有限窗口 141/144、物理兼容 91 个。[窗口](../pursuits/mub6/notes/seed1-window0900-kernel-20261206.json)。

**Seed 3 五个圆整矩阵完成。** 同一 packet 的五个谱算子界全部通过精确列表 Gram 内核验证，最后一项投影四阶耗时 160.68 秒，峰值 2020064 KiB。实际物理矩阵仍需区间及乘积误差绑定。[五矩阵回执](../pursuits/mub6/notes/seed3-list-gram-complete-kernel-20261206.json)。

**Seed2 实际投影消去。** `projected_first_cancel`、`projected_second_cancel` 和 `frozen_projection_eq` 在真实中心矩阵、原参数框架和真实二次张量上通过完整内核及具名公理审计，实际约 5.62 秒。至此正常图方程与通用物理残差使用同一投影及同一相位图；只剩整球高阶导数及 Jacobian 界实例化。[回执](../pursuits/mub6/notes/seed2-projection-cancellation-kernel-20261206.json)。Window1104 通过独立审计，窗口 142/144、92 个物理兼容。[窗口](../pursuits/mub6/notes/seed1-window1104-kernel-20261206.json)。

**Seed2 原始三阶算子。** 六个有限算术批、联合检查和实际 Jacobian 盒上的真实三阶算子上界均已通过内核；原始三阶射线绑定及 `proposal_cubic_bound` 随后也通过内核；整球真实方向扰动消费者继续核验。[回执](../pursuits/mub6/notes/seed2-raw-cubic-operator-kernel-20261206.json)。混合尺度圆整乘积误差的通用有理到实数算子运输已验收，开始原 Seed3 数字的具体绑定。[回执](../pursuits/mub6/notes/rounded-cross-product-mixed-scale-kernel-20261206.json)。Window0311 的原 Part03 达到 6GiB 限额，按第四根精确分割 4247 个原 hint 后通过原声明审计（仅 propext），窗口 143/144、当前兼容 93 个。[回执](../pursuits/mub6/notes/seed1-window0311-split-kernel-20261206.json)。

**Seed2 真正高阶射线。** `UnitJets.third_bound`、`fourth_fifth`、切向和二次方向界均已实际内核验收，三阶 47/10、四阶 92、五阶 450，保留原外半径。正在验证整球残差/直接 Jacobian 及实际物理芽正常图接合。[回执](../pursuits/mub6/notes/seed2-unit-jets-kernel-20261206.json)。

**Seed 1 全部有限窗口通过，兼容迁移尚未完成。** Window0911 原声明独立公理审计仅 propext，至此 94 个新物理兼容窗口和 50 个历史审计窗口覆盖 144/144。启动历史 50 个迁移，只有统一装配后才登记连续覆盖。[最后新窗](../pursuits/mub6/notes/seed1-window0911-kernel-20261206.json)。

**Seed 2 整球解析界通过。** `direct_residual` 和 `direct_jacobian` 在真实中心矩阵、真实一二阶预测器和原发布外半径上完成内核验证，标准三公理。最终物理芽、相位中心、全域严格性及 C1 装配仍在实际联合验证。[整球回执](../pursuits/mub6/notes/seed2-direct-whole-ball-envelope-kernel-20261206.json)。

**真实圆整乘积与闭包修复。** Seed3 原始三阶圆整算子、精确 W0 数值和真实混合尺度乘积误差 1/100000 已实际内核验收，原矩阵列与 Gram 行一致。Seed2 最终非 module 联合装配缺失 6 个私有导入数据；从原 checkpoint 恢复，与原公共及 server 摘要逐项匹配，不替换已有证明。Cap2346 原四阶全部 15 个 channel 批通过，projected 批仍进行中。Seed1 当前 144/144 同一物理兼容输入（历史 50/50 全部迁移）。 [乘积](../pursuits/mub6/notes/seed3-projected-third-product-kernel-20261206.json) · [闭包](../pursuits/mub6/notes/seed2-exact-private-import-recovery-20261206.json) · [四阶通道](../pursuits/mub6/notes/cap2346-quartic-channels-kernel-20261206.json) · [历史迁移](../pursuits/mub6/notes/seed1-precision96-historical-migration-20261206.json)。

**Seed 3 圆整四阶投影乘积。** 两个模块的实际列绑定、精确整数误差平方和及算子消费者全部通过内核，原 W0 和 30×256 raw 矩阵无改动；四阶乘积误差 21/1000000。真实左逆和物理张量绑定尚未完成。[回执](../pursuits/mub6/notes/seed3-projected-fourth-product-kernel-20261206.json)。

**恢复混合导入的私有模块部件。** 当 module 产物在非 module 联合消费者中缺失 .olean.private 时，优先使用 [精确恢复器](../pursuits/mub6/experiments/recover_lean_private_artifacts.py) 从本机原 checkpoint 恢复。它逐项匹配公共、server 摘要并在存在时核对 IR；不修改暖树/缓存，不以不同公共产物的新编译私有文件替代。Seed2 的六个部件已经用该脚本回归重现全部 SHA；恢复成功不是最终定理已通过的证据。

**Seed 2 完整 C1 正式验收。** 实际联合源 MUB6Joint.GenericSeedC1.Seed2.hC1 在目标锁下无额外解析证书前提（只接受源参数 w 与球内条件），保存原 theta、Mth、P、U、r、n 和正向 orientation。独立消费者 MUB6Joint.SeedTwoC1Audit.source_exact 直接以原 SourceData 字段陈述并实际导入通过，传递公理均仅 propext、Classical.choice、Quot.sound。最终 C1 构建约 342.32 秒，独立消费者 7.23 秒。Seed2 局部 Stage C 及全局覆盖/转移仍不完整。[完整 C1 回执](../pursuits/mub6/notes/seed2-complete-c1-source-kernel-20261206.json)。

**Seed 2 全窗见证与 Seed 3 左逆进展。** Seed 2 原始 144 个窗口已生成精确 96-bit 数值见证（1728 个第三根、285185 个 hint），13 个超过 3000 hint 的第三根以第四根拆分，严格核对拼接后的原始顺序；这些生成记录不是定理。已确认首窗三项公共对象与物理 Numerics 兼容，Seed2Geometry.InputBridge 实际验收四项定义等式无公理，757 个标签成员关系亦通过标准公理审计。[标签](../pursuits/mub6/notes/seed2-all-label-membership-kernel-20261206.json)。全窗队列按小窗优先运行；连续覆盖消费者初次 6 GiB 失败、随后 8 GiB 实际通过，仍需有限窗口、参数与表的前提。Seed 3 实际 left_identity、rounding_bound、left_op、left_defect、physical_left_error 通过标准公理审计；最后定理仍显式接受真实 Jacobian 差及真实逆算子前提，不计作整球 C1。
[Seed2 数值全窗](../pursuits/mub6/notes/seed2-all-96bit-witnesses-preflight-20261206.json) · [物理输入](../pursuits/mub6/notes/seed2-precision96-physical-input-bridge-20261206.json) · [Seed3 左逆绑定](../pursuits/mub6/notes/seed3-left-reference-binding-kernel-20261206.json)。

**Seed 1 连续覆盖闭合，Seed 2 具名条件消费者。** Seed 1 144 个兼容窗口全部联合导入，all_windows 实际验收仅 propext；published_covered 在原发布半径亦实际通过标准三公理（7.37 秒，约 6.75 GiB 峰值），此前 6 GiB 超限并未计入完成。下一主线为缺失物理边行 1–383，Block360 已排队。Seed 2 相同结构 cover_from_windows 亦在 8 GiB 配额下实际通过，依赖的物理参数及全窗仍待闭合。[Seed1 覆盖](../pursuits/mub6/notes/seed1-full-continuous-cover-kernel-20261206.json) · [Seed2 条件覆盖](../pursuits/mub6/notes/seed2-cover-from-windows-kernel-20261206.json)。

**Seed 2 原物理参数闭合。** 实际 ordinary_parameters、tangent_parameters 及字面量来源共九个模块通过标准公理审计；不更改 96-bit 物理输入。接续源中心表、五组根树、原发布半径与真实算子界。 [解析参数回执](../pursuits/mub6/notes/seed2-analytic-parameters-kernel-20261206.json)。

**Seed 2 发布半径连续覆盖消费者通过。** 真实三角表、五个根树组、table_ok、roots_ok、原源算子界和四个发布半径全部通过；实际 cover_at_published 通过标准三公理，仅保留有限窗前提。随后接合全窗与真实图边表，不能提前声称局部排除完成。[回执](../pursuits/mub6/notes/seed2-cover-at-published-kernel-20261206.json)。

**Seed 3 源数据及真实中心闭合。** 新的按 seed 参数化生成器保留源 atlas SHA、原矩阵与模板来源摘要，实际 Gram、强制完成、存储 Jacobian、原标量、原始 theta/Mth/P/U/r/n 绑定及 actual_phase_anchor 均通过内核。整椭球 strict_at 已实际通过（235.32 秒、约 2.79 GiB 峰值），实际投影左逆需要精确点态 Jacobian 误差质量；候选生成器将原 630 个点态误差的整数平方和绑定到 967/500000。 [已验收源中心](../pursuits/mub6/notes/seed3-source-center-numeric-kernel-20261206.json)。

**点态 Jacobian 误差质量运输。** FlexGate 与本地候选交叉核对，修正私有引理引用和 Op 导入后，通用 physical_entry_error_at、physical_op_error 已实际内核验收（3.71 秒，标准三公理）。从每项有理误差界及其平方和推出真实算子界，不再松弛成统一最大项。Seed3 的 630 项具体整数证书继续核验。[通用运输](../pursuits/mub6/notes/generic-jacobian-mass-kernel-20261206.json)。

**Cap2346 四阶绑定闭合。** 原 8 个投影列组共 5376 项、67 个实际模块全部通过；最终原声明 interval、jet_bound 在相同锁下标准三公理，最终体与先前分批版本逐字节相同（仅替换导入）。精确来源归档与核验摘要齐备，已迁入聚合树并从 SplitMixedBinding2346 恢复原 169 项前向队列。[完整四阶投影回执](../pursuits/mub6/notes/cap2346-projected-columns-kernel-20261206.json)。

**Seed 3 真实左逆闭合。** 630 个 Jacobian 误差以原冻结合成整数和原中心盒重算；实际 Frobenius 界 967/500000、参考展开 18/25、真实 CanonicalLeft 算子界 141/100 和原 W0 到真实左逆扰动均通过内核。原始两侧根盒消费者 actual_left_error 无额外数值证书前提。[回执](../pursuits/mub6/notes/seed3-physical-jacobian-left-kernel-20261206.json)。

**Seed1 物理边表 424/783，Seed3 真实切向闭合。** Block360 原 24 行及 Block360Audit.checked 实际成功，累计 18/33 个块，下一 Block336 已排队。Seed3 原整数切向提议、真实残差、源切向差、真实切向误差与正常图源切向整球消费者、提议谱界 1000001/1000000 全部通过；下一项为真实二次修正及投影高阶项。[Seed1 行块](../pursuits/mub6/notes/seed1-block360-complete-20261206.json) · [Seed3 切向](../pursuits/mub6/notes/seed3-actual-tangent-kernel-20261206.json)。

**Seed2 原框架字段。** 按原发布 U 及 2775 个原切向范数清单重建 Seed2 精确整数 Frame；Frame.check、原 U 逐项绑定、实际 Mth 行列式非零并提升至实数 IsUnit 均已内核验证。继续通用物理索引变换和 Mixed.SeedBallCert 的具名条件装配。[回执](../pursuits/mub6/notes/seed2-ball-frame-data-kernel-20261206.json)。

**Seed 3 真实二次张量。** 从原发布整数 tangent、normal_hessian 以及同一真实中心区间重建四个模块，精确校验二次残差平方和、LDL 正定、物理误差和真实正常张量，`true_source_hessian` 在原发布半径通过标准三公理审计（β＝699/500）。[生成器](../pursuits/mub6/experiments/export_seed_c1_hessian.py) · [回执](../pursuits/mub6/notes/seed3-actual-hessian-kernel-20261206.json)。三、四阶原系数到相同圆整投影矩阵的生成器已完成独立数值预检，Lean 实际绑定尚在验证，不计入 C1。

**Seed 2 条件球壳和通用高阶运输。** 实际 `SeedBallFrame.bounds` 把精确整数框架的列、Frobenius 范数通过 I6 双块索引运输；`Seed2BallShell.ball` 以原发布 θ/Mth/P/U/r/n 装配 `Mixed.SeedBallCert`，只剩显式 `Mixed.LocalMethod` 参数，三模块均通过传递公理审计。并行开发的通用 `GenericRawJetMass.rounded_mass` 和 `QuarticDirections` 的 256 有序坐标、范数及收缩公式也通过真实内核，供 Seed3–8 共用。[球壳](../pursuits/mub6/notes/seed2-ball-shell-kernel-20261206.json) · [通用运输](../pursuits/mub6/notes/generic-raw-jet-mass-and-quartic-directions-kernel-20261206.json)。

**大整数行质量装配。** Cap2346 QJac 原 21 个行质量均通过，但直接展开 List.ofFn 与逐行重写在内核超内存。改用独立小数值列表、有限索引函数等式与 `congrArg` 将行事实运输至原列表总和，再单独精确决定数值比较，原 `checked` 已通过，仅 propext、Quot.sound。原投影半径与矩阵不改变。[回执](../pursuits/mub6/notes/cap2346-qjac-row-mass-kernel-20261206.json)。

**实际三阶物理投影与 QJac 算子。** Seed3 的 1920 个原系数圆整误差、实际物理盒的误差界、同一真实左逆与投影提议的差、射线绑定共 14 个模块实际通过，其物理提议三阶范数上界为 503734450024113/156250000000000；四阶仍在验证。Cap2346 的原 QJac 整数汇总已接入 `operator_bound`，仅作整数 cast 的定义相等修复，实际内核标准三公理。分别保存[三阶回执](../pursuits/mub6/notes/seed3-actual-raw-third-kernel-20261206.json)和[算子回执](../pursuits/mub6/notes/cap2346-qjac-operator-kernel-20261206.json)。

**Seed1 Block336 与 Stage C 精确缓存。** Block336 24 个原行事实和独立消费者均通过，去重 448/783 行、19/33 块；下一原缺失区间 1–335。通用缓存模块把原 NN、SqN、JtZ、RtZ、BtZ 与节点检查拆为标签级 Packed，证明 unpack_pack、jointO_eq、jointU_eq 和 rowDecision_eq。对 Seed2 实际 0–31 标签逐一核对原 packed 值，原第 0 行前 32 对的精确段验证通过标准三公理；缓存版本 7.58 秒，原版本 10.96 秒，另有可摊销的 41 秒左右标签数据和绑定构建，不能以小样本外推整图耗时。[缓存生成器](../pursuits/mub6/experiments/export_cached_joint_checker.py) · [标签生成器](../pursuits/mub6/experiments/export_seed_label_cache.py) · [回执](../pursuits/mub6/notes/cached-joint-seed2-pilot-kernel-20261206.json) · [Block336](../pursuits/mub6/notes/seed1-block336-complete-20261206.json)。

**四阶系数对称运输。** 原 Seed3 四阶每行 256 个有序系数的三行批在 635.16 秒后内核报内存超限，未计通过。新的通用 `FourthSymmetry.canonical_coeff` 证明任意对称二次张量下两个原四阶整数多项式经过六步相邻交换后完全相同，`rep_cover` 精确把 256 索引映射至 35 个排序代表；这两项通用定理已内核通过。真实源二次张量、原圆整/误差表对称性及 35 代表项仍需实际核对。[通用对称回执](../pursuits/mub6/notes/generic-fourth-symmetry-kernel-20261206.json)。

**全标签缓存与真实四阶对称桥。** Seed1 全 783 个真实标签以原 Input 字节相同的源完成 41 模块内核检查，并证明原双向图保留位、原有序提示及原 segment 的缓存运输。Block312 已完成实际原 24 行及独立公理审计，去重 472/783 行、20/33 块，不因其他缓存完整而增加整行计数。[Block312 回执](../pursuits/mub6/notes/seed1-block312-complete-20261206.json)。[全缓存回执](../pursuits/mub6/notes/seed1-full-label-cache-kernel-20261206.json)。Seed3 实际源 checked_of_rep 通过标准三公理，真实 3–5 行采用 35 代表项的证明以 98.58 秒编译成功，原直接三行批以 635.16 秒内存失败，真实对称桥构建本身 633.85 秒；仍待完整四阶误差总质量和下游公理审计。[对称试验回执](../pursuits/mub6/notes/seed3-fourth-symmetry-pilot-kernel-20261206.json)。

**Seed3 独立直接解析叶及 Cap2346 条件消费者。** 实际 direct_budget_passes、projected_first_cancel、projected_second_cancel、frozen_projection_eq、及原单位三阶上界 327/100 均已通过标准公理审计；完整四阶、五阶和整球 residual/Jacobian 仍需接入。[Seed3 回执](../pursuits/mub6/notes/seed3-direct-partial-kernel-20261206.json)。Cap2346 原整块绑定超时，拆分后的精确 interval_of_checks、jet_bound_of_checks 通过标准公理审计，保留原所有条件；不能提前计为整球。 [条件消费者](../pursuits/mub6/notes/cap2346-qjac-split-proof-kernel-20261206.json)。

**全局索引闭包检查。** 完整原 cap 目标图的 SCC 检查得到唯一 sink（2758 顶点含边球），保留 2757 个种子，不能仅换锚进一步缩减。新的源生成器按原 cap 索引、group_index、kind、target 生成 117132 条保留 cap 标签和 Selected.Id 子类型；待 Lean 复验索引闭包，并将每一项绑定真实物理 htransfer，不以索引闭包替代几何闭包。[生成器](../pursuits/mub6/experiments/export_selected_atlas_targets.py) · [数值 SCC](../pursuits/mub6/notes/atlas-sink-scc-screen-20261206.json)。

**T1 语义与精确算术分线。** [原发布分类回执](../pursuits/mub6/notes/atlas-selected-t1-mode-screen-20261206.json)记录保留 103452 个 T1、其中 9597 个 leading-corner（4747 无绕数、4850 非零绕数，2061 个来源）、93855 个非线性。按原 (seed, group) 复用角坐标图；每个 cap 独立对照原 mask、绕数、向量、阈值、两个 π 端点和严格 Gram 条件。通用语义模块须从原真实 C1 见证构造允许的 RepO，并精确连接方向符号、角图、目标严格内点及 `SeedTargetEHolds`；T0 则从 `ChartedEntry.Valid`、`NamesCap`、真实球的 θ/Mth/r/o 绑定导出同一语义目标。非线性 C1 的全方向标量误差只作为筛选，不替代结构化余项。三个语义候选由 FlexGate 独立复核，验证队列仍遵守四 CPU 池；没有新增实际 T1/T0 转移计数。

**独立物理行缓存复用。** `export_seed_label_cache.py` 支持多个不冲突的 pilot 声明；对 Seed2 生成 757 标签的完整候选清单（66 模块）。`emit_seed_independent_rows.py --cached` 生成保持原 `Independent.RowCert` 类型及原提示/位图的行，新增 `CacheBridge.cached_segment` 用已经核验的完整标签等式把缓存算术运回原 `rowDecision`，不更改图绑定接口。只能在专用目录首次使用该选项，已有不可变输出不得切换模式。当前 0、756 两个真实行的缓存候选已生成，仍需实际内核检查。

**四阶叶进度。** Seed3 实际 10 个三行模块（源行 0–29、每行 256 个有序误差项）均编译成功，逐项核对相同源码、setup 与五个对象摘要。尚须整表误差质量及完整消费者传递公理审计，不计整球 C1。 [叶回执](../pursuits/mub6/notes/seed3-fourth-row-leaves-20261206.json)。

**并行语义复核结果。** FlexGate 三个独立额度账户按规则调度 GLM-5.3；T0、leading T1 两份静态复核完成，非线性首次达到模型输出上限，缩小范围后成功。发现原 tag、实图绑定与覆盖消费者的义务；两套实际 replay 的 SeedAtlasCapBounds 产物摘要不同，因此语义与 Gram 先在各自锁验证，不混合对象。[复核回执](../pursuits/mub6/notes/flexgate-t1-t0-semantic-reviews-20261206.json)。两条实际线性 cap 的双 π 端点精确 Gram 算术通过 [数值回执](../pursuits/mub6/notes/atlas-leading-t1-gram-pilot-20261206.json)；四个非线性原 cap 有精确点证明确实超过统一方向标量余项阈值 [筛查回执](../pursuits/mub6/notes/atlas-nonlinear-t1-affine-pilot-20261206.json)。均未增加实际 Lean transfer 数。

**Seed3 整表四阶误差与投影验收。** 10 个真实误差质量批、整体 `mass_bound`、`error_binding`、`mass_checked`、`raw_error`、`physical_projected_operator` 已通过内核，传递公理仅标准三项。首次四阶 line 消费者误用了三阶专用求和引理而失败，目前改用复数实/虚分量线性性和原逐项式重试；C1 仍未完成。[原四阶投影回执](../pursuits/mub6/notes/seed3-actual-raw-fourth-bound-kernel-20261206.json)。

**Seed3 原整球解析包。** 严格 linter 已清理，真实原四阶收缩 `proposal_fourth_bound`、`UnitJets.fourth_fifth` 及 `direct_residual`、`direct_jacobian` 全部通过内核和标准公理审计。随后以 8192 MiB 池预留及 Lean 内存阈值完成原 θ/Mth/P/U/r/n 的独立 C1 消费者，正式 [整球回执](../pursuits/mub6/notes/seed3-complete-c1-source-kernel-20261206.json)。6144 MiB 阈值的首次试编在导入阶段超限，未计入通过。[核验回执](../pursuits/mub6/notes/seed3-direct-envelope-kernel-20261206.json)。Seed1 使用原冻结 basis (21×21) 与 36 个真实中心箱的精确数值前检，规范左逆约在 [1.21007,1.21477]，选择有余量的 61/50 以及直接收缩路线；新预算在原 r/n 下有正裕量，所有物理界仍需内核运输。[Seed1 左逆](../pursuits/mub6/notes/seed1-direct-normal-inverse-preflight-20261206.json) · [预算](../pursuits/mub6/notes/seed1-direct-budget-preflight-20261206.json)。

**覆盖与转移分开。** 原 Seed2 24 cap 的历史极坐标源可按摘要精确恢复（95 顶点、380 严格有向邻接）；在当前球壳锁重建 generic polar 算术、五个真实模块、两个消费者。旧极坐标与当前球壳的 CapBounds 对象摘要冲突，不混用。在保留 2757 个种子中历史已覆盖 2080、缺 677，附原索引区间和补验清单；另 Fourier 边球 120258 极点/2036 模块待验。[覆盖清单](../pursuits/mub6/notes/atlas-selected-polar-reconciliation-20261206.json)。

**精确直接边阈值试验。** 原 `edgeOB/edgeUB` 的有理阈值仅依赖真实标签半径和，Seed1/Seed2 各 8 个半径值、36 个可能和；Python 逐阈值证明 floor/ceil 区间和边界邻点等价。候选 Lean 分离有限表检查与通用整数严格比较，保留低端 U 正性条件及缓存 joint 的原标签、提示、保留位。生成器 `export_direct_edge_thresholds.py` 已运行，真实 Seed2 全 757 标签绑定、36 个阈值与原第 0 行前 32 对均通过实际内核及标准三公理，耗时 6.15 秒对比仅标签缓存的 7.58 秒和未缓存 10.96 秒，另有可摊销的阈值/半径校验开销。[精确内核试验](../pursuits/mub6/notes/direct-edge-threshold-seed2-pilot-kernel-20261206.json)。Seed1 的 Block288 采用相同整数阈值运输在运行。 [阈值回执](../pursuits/mub6/notes/direct-edge-threshold-preflight-20261206.json) · [FlexGate 两项设计](../pursuits/mub6/notes/flexgate-structured-transfer-and-threshold-20261206.json)。

**T0/T1/T3 语义装配实证。** `PhysicalT0Semantic.physical_t0_of_charted`、`BoundT0.transfer` 及 named tag 消费者皆已通过实际内核，仍以真实 source/target chart match 为参数（不增加某个完整 cap 数）。LeadingT1 generic 在验证，保留原 Γ 操作与两边方向。T3 候选选中 2346/0/group44→edge0，分开原三项角绕数和 36 项距离绕数及各自排列；全帽实际余项和固定边图坐标必须独立证明。原 2346 的 58 帽覆盖与 35 个实际使用组源目录存在装配候选；1 T0 + 50 T1 + 7 T3 均仍有语义义务。 [T0 通用回执](../pursuits/mub6/notes/physical-t0-generic-semantic-kernel-20261206.json)。

**真实覆盖和通用转移验收。** Seed2 原 24 cap 的 8 模块在当前球壳锁通过，`published_hcover` 与 `shell_hcover` 仅依赖标准三公理。[原半径/原索引覆盖](../pursuits/mub6/notes/seed2-original-cap-coverage-kernel-20261206.json)。LeadingT1 与 LeadingT1Cap 的方位、4 角矩阵、真实 RepO 与严格目标半径消费者均通过；把原 rounded Gram 模块在同一锁重编后，真实 2569/5→2695、2634/35→2678 两个非零绕数帽的 `Valid` 和 `NamesCap` 通过。需继续具体两球的源/目标绑定，故不计完整转移。[通用](../pursuits/mub6/notes/leading-t1-generic-semantic-kernel-20261206.json) · [两原帽](../pursuits/mub6/notes/leading-t1-rounded-two-cap-kernel-20261206.json)。非线性 `T1AffineTube.transfer_of_parameter_bound` 与含标量算子余项的 `transfer` 也过内核；用真实结构化余项和真实侧符号实例化才有具体转移。[通用非线性](../pursuits/mub6/notes/nonlinear-t1-generic-semantic-kernel-20261206.json)。

**选集最大值消费者。** `SelectedTargets.Core` 和 `SelectedGreatest.greatest_of_selected_covers` 实际内核验收，原 2757 个保留种子的 subtype 输入，所有球、边图、覆盖与转移前提仍显式。后续纯 cap 目录使用只含真实直接依赖的 setup，确保分片编译顺序可任意调整且无同名产物覆盖。全部 332 模块的原索引检查以及 seed/edge 的具名目标闭包消费者已通过；从同一 pinned atlas 原 cap/group/target 数据独立重生成全部源逐字节相等。[完整索引回执](../pursuits/mub6/notes/selected-atlas-all-target-index-kernel-20261206.json)。[条件最大值回执](../pursuits/mub6/notes/selected-atlas-conditional-greatest-kernel-20261206.json)。

**实际 C1 源模板批量化。** FlexGate 两模型任务分别审查原 direct assembly 和 raw-jet 生成器；按照已验原 Seed3 源清理旧的三阶专用四阶求和错误，使用 `export_seed_c1_verified_physical_templates.py` 和 `export_seed_c1_verified_direct_assembly.py` 明确绑定原 W/Mth/投影误差、切向与二阶 proposal、原 r/n 与所有预算。Seed3 默认数值、切向、Hessian、六物理模块和七解析模块逐字节回归通过；Seed6 89 模块真实 source packet 候选已生成并做拓扑依赖检查，Seed8 标量和 13 个模板亦可生成。旧 Seed6 stored Jacobian 的 Gershgorin 左逆试验不通过，数据模块采用显式 `--stored-angles-only`，只检查 P 与三角数据，现有 direct route 以真实物理 rank/left 叶替代此不必要的旧 rank 消费者。具体 C1 仍待完整内核，候选不计完成。[完整候选](../pursuits/mub6/notes/seed6-c1-full-candidate-preflight-20261206.json) · [外部复核](../pursuits/mub6/notes/flexgate-c1-generation-audit-20261206.json)。

**Seed2 的 C2 开发拆分。** 已知原 24 cap 连续覆盖和真实 C1。9 条 T0 的精确原 group/target/winding 候选和 10 条 leading T1（20 个 π 端点 Gram 精确预检）可直接消费已验通用语义；cap20 的目标是同一 Seed2，source/target 格式相等可复用原球壳。其余 5 条全部是共轭后的右下 3×3 角；源 RepO 的侧符号运输有候选，实际法向投影界仍待。原 cap11 的现有方向估计界 0.082298，相比所需的 0.0064 尚不足，继续以原实际残差与结构化余项验证。候选不计原物理 transfer 数。Seed3 Stage C 没有逐项 trace 的当前可用验证；固定 Python/Arb 历史统计预期是 744 标签、20653 bins、2721437 步，不能用旧 685 或 Julia 682 标签摘要替代，待原实际捕获。

**Block288 和实际 Seed3 trace。** Seed1 整数阈值版本 Block288 的真实 24 原行与独立审计均通过，累计去重 496/783、21/33 块。已验 proof-only 源保留在单独的 `formalization/seed1-threshold-20261206`，与原同名 Row 对象不能混装；生成器 `export_seed1_threshold_original_rows.py` 在原 Block288 逐字节回归通过，下一段 [264,288) 已准备。Seed3 的固定 Python/Arb 捕获实际通过，原二进制归档 SHA f1f18ac0…，准确重现 20653 bins、744 标签、2721437 步，已准入原输入几何及 144 窗/277140 上三角对范围。仍无 Seed3 StageC 内核结论。[Block288](../pursuits/mub6/notes/seed1-block288-complete-20261206.json) · [Seed3 trace](../pursuits/mub6/notes/seed3-stagec-trace-admission-20261206.json)。

**Seed2 实际 96-bit 物理图。** 现正捕获全部 757 原标签的物理行。首行及 Data/T2Data/L2Data 与原 pilot 逐字节相等，但是物理保留图并非旧 Arb 图的逐 bit 相同副本：最初 82 个完整行已有 20 个额外 O、58 个额外 U 和 2 个减少的 U 保留边。后续只以真实物理保留位和提示生成双向图，再单独核验 no_two_six，不将旧图或旧 coloring 代替实际图。Seed2 九条原 T0 的同壳锁 Gram/NamesCap 已通过，真实 source shell/tag 转移消费者正在修正重编。 [九帽回执](../pursuits/mub6/notes/seed2-nine-t0-gram-kernel-20261206.json)。

**Joint 有理量转整数前置试验。** 原 Seed1 的 88,478 个单标签 multiplier 使用键均唯一，额外逐 hint 缓存不能复用。精确取原有理参数共同分母可以保留三个 min 分支并把 O/U 余项和修正作整数比较，Seed1/2 的 8 半径、36 半径和分别得到 248/245-bit 公共分母，896 个纯有理算术实例各自通过。候选 `ScaledBall.ebInt_eq`、实际半径表仍待 Lean，完整 joint O/U 等价和真实性能回归尚未完成。 [数值前置](../pursuits/mub6/notes/joint-scaled-coefficients-preflight-20261206.json) · [FlexGate 复核](../pursuits/mub6/notes/flexgate-joint-integer-scaling-20261206.json)。

**Seed2 九条 T0 边界消费者验收。** 原九帽的 `Seed2T0Boundary.transfers` 已通过内核，独立 `Seed2T0BoundaryAudit` 直接消费 cap1→2428 的原帽条件并检查 `transfers`、`cover_of_remaining_t1` 的传递公理。源码已归档到 `formalization/joint`；结果仍需真实 `LocalMethod`、目标球 chart match 和剩余十五帽。组合 19 帽的计划重新核对了九个 T0 前驱对象、103 个 RecordFree 前向依赖以及 40 个公共边界产物，现执行 10 个 leading T1 的源壳消费者。[实际九帽回执](../pursuits/mub6/notes/seed2-nine-t0-boundary-kernel-20261206.json)。

**实际图独立审计入口。** `seed2-actual-graph-audit-candidate/audit_graph.py` 对原 757 个半径及物理输入、原行摘要、提示、正反保留位进行独立核对；9 行 5784 原对的小样本实测、11 份输出逐字节重放及 5 个回归均通过。样本增加 4 O、5 U（只代表抽样），全量齐备后才输出实际 O/U 表与图绑定消费者，随后单独运行 ranked_cover 并验 `no_two_six_actual`。不可使用历史图代替。

**完整实际物理图准入**：Seed2 757/757 独立检查通过，全 286,903 个原对。同一实际图 SHA 21df14472388…，相对旧图 O 增316、U 增353/减18。实际行缓存候选、32个原区间绑定、具名独立消费者及原 ranked_cover 已生成；一轮覆盖757顶点、509个独立掩码、125核查模块；仅源和数值审计，内核 `no_two_six_actual`、所有原物理行和 Stage 仍待。归档 `seed2-physical-96bit-rows-20261206.tar.gz` 760 个成员（757行+3原输入），逐成员复读摘要一致。[完整图与捕获回执](../pursuits/mub6/notes/seed2-physical-96bit-complete-capture-20261206.json)。

**cap11 独立解析复核**：精确四次混合反馈的有限候选 <0.0064；FlexGate 确认后验投影余项估计须使用真实 `F`、同一根和独立投影 Picard 差界 `kc`，不能直接以 q 替代。无 sorry 的本机候选已编写，35方向回读到真实源与解析投影差界的 Lean 绑定仍待。[独立解析复核](../pursuits/mub6/notes/flexgate-cap11-projected-inequality-20261206.json)。

**实际 Seed2 全缓存验收。** 精确 757 个原 `Packed` 数据及 `binding_eq` 的全部 66 模块已通过，实际全捕获所用三份输入与 pilot 完全相同；旧 CacheBridge 仅因缺登记 `IndependentSegments` 而失败，新的物理断点 runner 显式核对原源码、setup、对象和后继回执后补建。图-only 队列不依赖缓存；132 模块含 125 个独立核查叶和显式实际图 `CapturedColorAudit.no_two_six_actual`，已投入单独计算槽。[缓存回执](../pursuits/mub6/notes/seed2-full-label-cache-kernel-20261206.json)。

**整数 Joint 优化的下一轮候选。** FlexGate 修复 U 只用原第 12 维提示、`jDU` 实际签名、Int→Nat sqrt 输入、正 Z 与原余项比较后；本地将 8 原半径、36 原半径和、公共系数和 32 原对组成逐项 `List.all` 的具名证书，setup-only 已过。实际 `ScaledBall`、`ScaledJoint` 及 32 对性能与标准三公理仍待。[候选及审计](../pursuits/mub6/notes/flexgate-joint-scaled-full-candidate-20261206.json)。

**Seed2 全行阈值变体验前。** 复用已验实际阈值 `DirectThreshold.rowDecision_eq` 和全 757 标签缓存，只更换私有 `CacheBridge` 并保留原 4,860 Part、757 原行、原提示、实际图及消费者。1,044 个实际兼容 forward 模块通过检查；旧 pilot setup 的 9 个与阈值源无依赖的缓存对象不引入新闭包，避免与全缓存同名冲突。待同锁实际 bridge、原首行分片及性能验证再批量运行。[静态回执](../pursuits/mub6/notes/seed2-threshold-full-row-preflight-20261206.json)。

**10 条原 leading T1 实际语义核验。** `Seed2LeadingT1.locators` 和 `transfer` 在完整同壳锁内核通过，涉及原帽 0、3、7、9、10、12、13、14、20、22；原 `row` 的目标、同一 Γ 操作、四角矩阵、原 winding 与原 `Cap.Hits` 保持。`Seed2LeadingT1Shell` 第一遍仅因全称有限矩阵 `Decidable` 推断失败，现按实际 16 个 Fin4 坐标分别 `decide +kernel` 重验；后续组合 19 帽仍保留 17 个外目标绑定及 5 个 opposite 帽。[真实原 10 帽回执](../pursuits/mub6/notes/seed2-ten-leading-t1-semantic-kernel-20261206.json)。

**原最小闭合集的双向审计。** `check_atlas_minimum_closed_targets.py` 从同一原 117,132 retained cap target 数据构建两棵显式树，反向所有 2776 原索引可经原有向路径到 edge，正向恰 2758；逐边、闭包和路径终止独立校验。任意非空闭合集都必须含整个终端 SCC；任意 seed anchor 只能免 `hf` 参数，不能规避原边球。新的同锁 wrapper 在准备：[有限图回执](../pursuits/mub6/notes/atlas-minimum-nonempty-closure-20261206.json)。

**cap11 混合余项的泛化验证。** 独立 FlexGate 模型给出全实数精确代数分解与二阶余项界，本机候选进一步将之写成 `r2` 的两个 norm≤1/2 权重加真实线性 BC 项，复用原 `mixed_bound` 形成任意输出维度（21 或 4）的 normal/target 估计。待同锁编译；不增加完整 cap 计数。另准备 `seed2-opposite-five-candidate/screen_five.py`，仅重绑五个真实目标和同一源数据，cap11 完整回归后才筛其余四个，尚未运行。[外部与本机候选](../pursuits/mub6/notes/flexgate-cap11-mixed-phase-20261206.json)。

**Seed2 实际图 no-two-six 已完成。** 所有 132 个模块、509 个独立掩码、原 bit 表与独立实际捕获表的 `rfl` 绑定，以及 `CapturedColorAudit.no_two_six_actual` 的传递公理全部验收。独立重构每项 setup、源码、对象、实际导入依赖签名与日志 SHA；132 个源文件压缩归档。原 286,903 物理对仍须证明，[图-only 内核回执](../pursuits/mub6/notes/seed2-actual-physical-color-kernel-20261206.json)。当前阈值 `cached_segment` 通过标准三公理，原行0前64对 `Part000` 实际通过（14.24s，2.10GB峰值），完整行0–23 在跑，[首段回执](../pursuits/mub6/notes/seed2-threshold-first64-kernel-20261206.json)。

**保守超图加速候选（不更换已验原图）。** 在原实际单轮 509 掩码与 5 选择下，可保留所有原 O/U 边，再将未被任何共同掩码禁止的 O 边加入，U 则仅加两端各在对方 covered 的边。`screen_monotone_color_graph.py` 对全部原对、掩码、双向位及 757 行真实提示独立检查，实际增加 5,384 O/24,178 U，省 10,864 个 joint 原缺边比较（16.79%）；仍需新超图独立 no-two-six 与剩余物理证明，禁止沿用原 no-two-six 的单调性。所有真实原输入只读，原捕获不改，新增 keep 与逐原行哈希留独立源码候选。[精确候选回执](../pursuits/mub6/notes/seed2-monotone-color-graph-preflight-20261206.json)。

**Seed2 leading 源壳绑定已验。** `Seed2LeadingT1Shell.shell_matches`、`transfer_shell` 与实际 cap20 自身目标 chart 同时解除 source/target 匹配通过内核，仍以 LocalMethod 和其余外目标为显式条件。19 帽合并正在验证。[实际壳回执](../pursuits/mub6/notes/seed2-leading-t1-shell-kernel-20261206.json)。

**Seed2 原行0 完整验收。** 覆盖757个上三角对、全部12个 Part、原 Hints、实际 CacheBridge、RowCert 与独立 source_pair。实物重构16个 setup/导入签名，1044个 forward 模块角色 SHA 复核成功，所有标准三公理。行1、2目前也有独立回执，待整块归档；旧独立 row756 真实捕获与本次全量 JSON SHA 字节相同，但阈值锁统一全图仍须接合。[首行完整回执](../pursuits/mub6/notes/seed2-threshold-row000-complete-kernel-20261206.json)。

**原非零绕数 T0 剩余线。** 保留13,519个 T0，13,432 零绕数、87 非零（67 原源、70 目标、12种非零 winding）。`export_t0_nonzero_rounded.py` 与 `RoundedT0Winding.Row` 候选复用真实 π 双端点、原相同 corner 和 `physical_t0_of_charted`，独立另从原 atlas 重算了 174 个目标线性图及原 locator，25模块同壳锁 DAG 已静态准备。实际圆整因子/Lean 内核仍待。

**保守超图独立复核与下一步。** FlexGate 确认任取 A0 的五个掩码即可独立鸽笼反证，不能从旧图无双六团推超图。正在准备直接消费构造图的有限位绑定。另有 `optimize_color_mask_growth.py` 的有界 cost-aware mask growth 候选，仅允许保持原 O 独立性的增员，每次严格计算新增 O 缺边成本与新 U 保留边收益，最终重算全图；尚未运行。[独立数学复核](../pursuits/mub6/notes/flexgate-monotone-color-review-20261206.json)。

**精确第五尾项**：FlexGate 提出在已有 Banach `fifth_order_bound` 上减去真实三/四次向量，不丢失目标投影抵消；本地修复原导数签名和零类型，准备任意输出维度的真实二次相位第五导数消费者。[候选回执](../pursuits/mub6/notes/flexgate-fifth-exact-tail-candidate-20261206.json)。


## 本轮实际验收与待验加速（2026-12-06）

- **Seed2 全连续覆盖**：原144窗口及实际共同 Numerics/Data/Tangent/Labels 对象逐项重哈希；`AllWindows` 与 `PublishedContinuousCover` 独立通过，后者标准三公理。6 GiB 初始化失败保留日志，8 GiB 正常退出（12.54秒，峰值6,716,084 KiB）。全部2,188份精确实际源及182个等价分片替代已归档。重放入口 `.replay/flexgate-development-20261205/seed2-all-windows-assembly/run.py --memory-mib 8192`；[回执](../pursuits/mub6/notes/seed2-full-continuous-cover-kernel-20261206.json)。
- **Seed2 C2**：`Seed2C2Assembly.cover`、`Audit.all_24`、`accepts_cover` 已在同壳锁实测；原19帽转移组合仍显式要求 LocalMethod、17外部图匹配及5条 opposite。独立复算五个目标11→5、18→501、19→0、21→3、23→461的原35代表方向，4,375个系数、10个端点 Schur 界、20个正 Gram pivots；严格余量约0.00611–0.00812。只属数值预检，实际三四阶有限表、五阶真实读出和投影根反馈/符号仍需内核。[条件C2](../pursuits/mub6/notes/seed2-c2-nineteen-assembly-kernel-20261206.json) · [五帽预检](../pursuits/mub6/notes/seed2-opposite-five-independent-preflight-20261206.json)。
- **Seed2 保守超图变体**：精确数值优化只增长已验原509个 mask，6,409次改进，原图保留位不删、原3,785个选择不变；独立重建图 SHA `414b8ea173098ae70b28fe6d61fc06197763081aa72ddd96836350cfaa229989`。新增3,417 O/49,034 U 边，候选 joint 数减少26,283。后续独立证明 `RowCert.grow`、新图无双六团和32块新 bit 绑定；原完成行0–7的回执须与新图 O/U 双向四位核对后才复用。新图源仍未通过 Lean。[预检](../pursuits/mub6/notes/seed2-optimized-monotone-graph-preflight-20261206.json)。
- **Seed3 条件球壳**：三个实际模块及独立 `source_exact/source_norms/source_excludes` 均正常退出且白名单通过。其原坐标和半径绑定真实 C1；原32帽/135顶点连续覆盖及同壳消费者也已通过9模块，仍待各帽实际转移及 LocalMethod。[32帽](../pursuits/mub6/notes/seed3-original-cap-coverage-kernel-20261206.json)。重放 `seed3-ball-shell-candidate/run.py --build` 和 `seed3-boundary-cover-candidate/run_hcover.py --build-through shell` 均要求单线程8GiB池，不同时写前驱。[回执](../pursuits/mub6/notes/seed3-ball-shell-kernel-20261206.json)。
- **非零 T0**：87条、67个原源、70个原目标；实际11 shard 的3,480个映射项和4,350个因子及残差已独立回读，最小严格余量为1707459253/9007199254740992；25目标 setup 准备完成；通用双π端点插值、原定位绑定、实际首8条及独立消费者4模块已内核通过，继续全批。[首批内核](../pursuits/mub6/notes/rounded-t0-winding-pilot-kernel-20261206.json)。用 `rounded-t0-winding-review/run.py --build-through generic|pilot|all` 分阶段实测。原真实 ChartMatches 仍为前提，非完整帽。[预检](../pursuits/mub6/notes/rounded-t0-nonzero-87-preflight-20261206.json)。
- **定点整数 joint**：`ScaledBall.ebInt_eq` 三个 min 分支和真实 Seed2 的8个半径表已验；全 joint O/U 等价修复中，须独立保留 U 只含 jy12、真实 jDU 参数、正 D/Z 条件。不能从局部球等价宣称全行加速完成。[回执](../pursuits/mub6/notes/joint-scaled-ball-seed2-kernel-20261206.json)。

当前 4 CPU/24 GiB 调度为 Seed2 原阈值行4GiB、Cap2346 实际 QJac 6GiB、非零 T0 全批8GiB、ScaledJoint 修复4GiB；任务退池后依次补超图通用运输、Seed2 LocalMethod 框架、非零 T0 和 Seed6 C1。FlexGate 独立审阅和本地 source-only agent 不启动额外 Lean 作业。


**后续验收增量。** Seed2 优化图42新模块与32块新图绑定全部正常退出，`Audit.literal_no_two`、`RunAudit.row000_pilot` 独立验收：不将其计为原物理全表。全87条非零 T0 的聚合语义，Cap2346 QJac 全84模块 `interval/jet_bound` 已验。定点整数 joint 全等价和8/36实表、首32原对通过，但实际耗时10.16s，不能声称优于阈值方案。整数Gram共分母缩放正确的2D²代数证明已过核；实际原表及性能另验。更新 FlexGate skill 后按 normal + paced + balanced 明确指定 MiniMax-M4、GLM-5.3、K3.1-Pro 独立任务，每份输出仍在私有目录复核；输出上限失败和无实际接口候选不得合入。[跨模型调度](../pursuits/mub6/notes/flexgate-diverse-dispatch-20261206.json)。


**新队列与真实源。** 已实际通过Seed3原14条零绕数T0，全部三模块、真实源球壳及独立原cap消费者；原唯一leading T1（cap18/group6/target688）真实数值和同锁setup已完成，三模块验证中。Seed1真实direct和projected包均经独立核对，仍要求实际C1源模板绑定。Kimi的通用 projected_of_derivative_bounds 在真实相同凸域的两个单独算子导数界下推导目标后验界，两模块已过核；不把此结果计入任何已闭合cap。优化图的前24完整原行运输不重复原有理计算，第二块[24,48)才做真实优化图算术。附加新 screen_redundant_polar_caps.py 仅数值探索删除原冗余cap：双对偶凸包严格支持边界是候选条件，任何删除都要求新的精确有理顶点/邻接覆盖内核与原 cap index 绑定，不能凭浮点修改全局目标闭合集。


**非 leading T1 的真实分类修正。** Seed3 原17个非线性 T1 全为 weighted_target（8 opposite、9 mixed-corner），不能假定所有行列均位于反角块。实际 C1 的 W=1.41、β=1.398、τ=0.001381、raw rounded third=3.41、raw error=137/125000（需实际原中心盒）均从已验原源码核对。下一数值入口 capture_seed_weighted_caps.py 固定原发布及上游，提取实际原转移的加权 T0/T1/T2、C W 和原目标/方向裕量；可另比较直接已验 tube 的候选后验估计 b0+kτ，其源物理根与导数、加权 Taylor 绑定仍须 Lean。原16个 seed 的531个帽上筛查438个删除候选，无严格浮点正候选，故不以此改原闭合集。


**加权实际重放与否证。** 固定原 upstream 的 Seed3 weighted verifier 全17条实际 Arb 接受，记录原 group/角块/目标、C W、加权 T0/T1/T2 和两种侧符号余量的精确区间。直接后验 b0+kτ 比较在全部17条失败，且新τ大于原τ，不能沿用原小根前提。优先恢复原 sharp 计算：k0=c*r+a2*r²/2+L3a*r³/6，k=k0+(d+L3*x²*base)τ+L3*x³τ²/2，并以独立真实参数张量和原物理标架为输入。通用投影 D W 导数界及零管后验均已内核通过，实际 source-specific 消费源码待过核。原 QJac/Cap2346、Seed1 hybrid、Seed2优化新行仍分别在资源池推进。

**真法向数包/条件消费者。** `capture_sharp_normal_tensors.py` 固定上游，提取原 W、U、H₂、X、中心乘积，以及 c/d/a₂ 原 30×84/441/336 raw 张量、21×对应列数投影和90个 L₃a 项；`check_sharp_normal_tensors.py` 用整数端点独立重算全部18,081个投影元素并验证区间相交，四个原标量端点完全一致。这只证明数包算术一致，不证明独立的真实算子范数或连续物理张量包络。原小 q/τ 需以相应三阶参数和二阶法向路径真实绑定；通用 [sharp_split](../pursuits/mub6/notes/sharp-normal-rate-generic-kernel-20261206.json) 只在显式导数假设下完成积分。FlexGate GLM Flash 的审计含错误 Fzz 公式（应为 `-(d^2) exp(iφ)`），不接收该中间公式；MiniMax-M4、Kimi 分别实现原子精确导数与第三阶范数候选，均须内核复验。Seed2 projected-direct 生产者源锁有同名不同对象的依赖，不能把两套 setup 并集直接装配；已准备按真实 Seed2 C1 锁重编三个通用前驱及源消费者。Seed3 leading T1 已实际完成，使条件转移达到15/32；Cap2346 10模块真有限尾部通过，仍有原 entryMatches 与 mass² 证据义务；冷队列余77独立原叶继续。Seed1 hybrid 41/59，Seed2 32/757。

**细化真中心而不是放宽目标球。** 原 Seed3 h/v 侧根盒、同一强制补全 `actualH` 的精确三角/原根索引不动。已验 `FineCenter.actual_fine` 使用 80bit 中心整数、2⁻⁷⁵ 真补全残差、原逆预条件器和原根盒，证明36个真实细盒半径2⁻⁷⁰。此后采用细 A0/W0 及真正常方程残差证明，不使用粗 1/4096 reference 近似来声称精细误差。原 raw 25,830 个元素、90个中心乘积、18,081个投影全部独立 dyadic 运算复核。新增 `check_sharp_normal_monomials.py` 独立精确区间 LDL 检查曲率谱界、2×2幅值 Gram 和速度/法向质量，共90项，sum≈47.15936524；独立 `SharpScalarBudget` 已内核证 (q<0.192197) 及同一原 (	au) 的 strict 不等式。三个 rounded Gram 由 `emit_sharp_normal_gram.py` 生成、C/a₂ 已真正过核，但真原 W/H/U/H₂ 算子误差尚未绑定。跨模型审查中 MiniMax M4 output limit 无成果，Kimi 三阶范数候选待最终 linter 修复，GLM Flash 重定义 Op 导致不正确的界，拒绝采纳；本地独立精确 scalar normal jet 和实际 Op inverse residual 已验。Cap11 保留 Normal 正性失败回执并修复，原目标四阶15模块可独立引用。Cap2346 原4GiB两类失败后分片/8GiB前预检保留且不虚计通过。

**下一源绑定。** `FineJacobian.actual_jacobian_error` 已证原真实 Jacobian 与 A0 算子差≤2⁻⁴³，且真实源同锁消费的有限正常方程残差通过。Kimi corrected `scalarThirdBound`、通用 `FineMatrixNorm.residual_perturbation` 和 inverse_gram 都过核。FineLeft 数据和导入已准备，待真 W0 bound；FineTangent 采用精确原 M/frame 的正规修正提议，利用真左逆与细盒残差而非替代切向。原三类 c/d/a₂ rounded Gram 全部已过；`capture_sharp_predictor_tensors.py` 以整数 dyadic 重算原 T3/T4 的完整序列（9,600 raw、6,720 projected），生成实际数字候选，须验 T3/T4 内核和真物理误差。90项的同一原幅值、速度和曲率另独立重算第五界，和≤107.618，不能沿用粗 direct L5=469；第五标量和与法向实际射线绑定候选正在核验。

收尾检查：T3 rounded Gram 和 `SharpFifthBudget.fifth_budget` 已实际通过标准三公理，T4运行中；GLM实际射线候选有错误省去参数 t 的声明，未采纳，独立原射线源码修复 import 后待下一槽。Seed2原优化物理45/757行、第二块21/24，Seed1二分覆盖语义已过核，仍须完成实际Strict、C1、独立source_exact。

**Seed1 C1 真源闭合。** 59个实际模块及正确原源 `MUB6Joint.Seed0001C1Audit.source_exact` 内核通过；原 r/n、真左逆1.23、τ=0.002093、原立方域全部保留。旧256单元仅12个沿原轴细分，各子域明确覆盖；最终268叶过核。接下来老StageC仍有287行待验，原 C2 29帽（15 T0/4 leading/10 weighted）逐条绑定；不能从C1声称C2或全局闭合。Seed2原优化[0,48)实际完成并总装，下一[48,72)新行运行。

**Seed3 两路径与物理误差证书。** 真 W0 误差≤10⁻⁹；实际法向 Jacobian 在参数射线、固定参数后的法向射线分别与真实 weighted phasor 曲线相等，`SharpRayConsumer.sharp_applied_bound` 已内核证两路径之和的积分界，仍明确五条范数前提。通用原五类 raw interval soundness、原flatten索引、Kimi Euclidean逐monomial求和、MiniMax 2列Gram criterion已过核。独立精确 `plan_sharp_actual_tensor_bounds.py` 预检五类拟真 source 比较盒，归档原35,430个 raw 数值、各误差和原投影Gram配对；其中T₄仅将预算4.468210加到4.468211，保持同一原r/τ，独立 `SharpScalarRevised.revised_strict` 已过核。切向重算需分离 exact proposal、原120项残差与语义装配（原单文件超时/终止）；15模块中的14个数值/数据模块通过，语义运行中。下一 FineHessian 使用真 W·A=1 和原正常方程残差，不更换原实际 Hessian；原物理 inputBox、raw entry 及组合算子误差逐项待验。Cap11已验15模块，Normal 正性修正的同锁重验已启动。

`SharpRawRounded` 通用精确原参考矩阵/误差矩阵Frobenius和不同二进制尺度cross-product定理已内核通过。由真实原数包生成46模块，先证W0字面量身份、各真实原raw参考范数与精确投影误差，独立于物理 `rawBox` 绑定。切向14源数据/有限检查已标准真实编译归档；若语义超限采用独立 Binding/Residual/Final 17模块后备，已有原叶不重算。Cap2346 mass统一分片源码可逐字恢复28原声明文件、保持84原公开定理签名与原Bound；所有732 setup仅静态验收，最小2模块入口待资源。

实际 W0 字面量身份的独立消费者已通过；46模块中 CData 重复命名的 lint 不是数学失败，已更名且不改变矩阵或原索引，保持原WRows对象暖复用。候选 FineHessian 分离为17模块（真实原右端残差、原frame参考差、语义绑定独立验），必须待真实 FineTangent 语义对象后才启动。当前4 CPU资源池为Seed2[48,72)4GiB、Seed3细切向8GiB、Cap11原Normal8GiB、Seed3数字证书4GiB四条；Cap2346统一mass最小入口暂排队。

### 10:43 继续验证的并行线（2026-12-06）

- **Seed2**：原 Cap11 `Normal` 和 `Audit11` 同锁实际退出0，17原模块齐备（峰值7,958,572 KiB / 825.97s；消费者7.65s）；沿用同一冻结 normal 基础，原 Cap18/19/21/23 的各自读出/目标审计再验。此审计不替代真实非线性 transfer。另实际优化物理行56/757（第三块8/24）。
- **Seed3**：10个模块 WRows/C 原数值参考及投影误差通过。DData 4GiB返回134，保留失败；`split_sharp_numeric_data.py` 按原声明边界无损拆 D/A2/T4，反拼 SHA 等于原源码，8GiB D 再验。切向语义聚合仍在执行。后续 FineHessian→SharpPhysicalInputs→`emit_sharp_physical_tensor_entries.py` 生成的160模块（全35,430原条目，默认16列分片、逐行合并）→五类实际投影算子；未实际验证的源码保留为候选。
- **Cap2346**：原 R0B00 的分片入口和消费者4GiB重放；原89/169对象计数未凭静态候选增加。
- **FlexGate**：10:38实时面板 normal + 5h paced + balanced；GLM-5.3 承担实际 C/A2/D 方向 contraction，Kimi K3.1-Pro 承担真投影90项分解/L3a、L5；两个独立账户锁、两个 scratch 目录，只交候选源码，Lean 验证由本机统一资源池完成。

证据：[Cap11完整审计](../pursuits/mub6/notes/seed2-cap11-frozen-fourth-audit-kernel-20261206.json) · [C数字表核验](../pursuits/mub6/notes/seed3-sharp-c-numeric-kernel-20261206.json) · [声明分片候选](../pursuits/mub6/notes/seed3-sharp-numeric-split-candidates-20261206.json) · [真实条目源候选](../pursuits/mub6/notes/seed3-sharp-physical-entry-candidates-20261206.json)。

### 10:54 原 sharp 物理 monomial 专项（2026-12-06）

- 以原 H(2⁻⁷⁰)、U(2⁻⁴¹)、H₂(2⁻³²)、W(10⁻⁹) 的计划真实盒重算所有90项。原捕获盒的单项余量不够覆盖全部计划真实盒；176个上界字段精确有理微调后仍保持原 L₃a/L₅ 总预算。4×4曲率中点使用整数 Gram 因子并保留真实条目误差 2·2⁻³²、算子误差 8·2⁻³²；不替换真实曲率矩阵。37个候选源分开验证数字 Gram/标量和以及真实源条目。
- `emit_sharp_source_norms.py` 产生 U/H₂ 的转置参考 Gram 与 W 的原方向 Gram；原 L₃=6.703768 通过 W=1.3684009 的精确平方预算，尚需实际内核及源绑定。若改用已证较粗 W≤1.41，数值预检显示 L₃=6.91 也保留原 (r,τ) 的严格裕量；优先原预算方案。
- 切向语义17模块 fallback 中 `Binding` 11.86s、`Residual` 6.47s 实际退出0；原最终误差聚合同锁重放中。D 原数据定义/四数字命题全过核，D投影分片继续。
- FlexGate 10:51 刷新；实际 GLM 候选末尾错误地遗漏 `weights`，未接受，已交独立修复线。Kimi 的原90项投影解析线仍运行；MiniMax-M4 新调度负责真法向两阶剩余界。保留派发与验证日志，不按模型自报计证明。

[90项真实盒预检和归档](../pursuits/mub6/notes/seed3-sharp-physical-monomial-preflight-20261206.json) · [三源范数候选](../pursuits/mub6/notes/seed3-sharp-source-norms-candidates-20261206.json) · [切向实际16叶](../pursuits/mub6/notes/seed3-fine-tangent-semantic-leaves-kernel-20261206.json)。

### 11:08 实际真切向与 sharp 数字层（2026-12-06）

- 切向原最终声明 `FirstTangent.Seed3.FineTight.actual_tangent_error` 已实际退出0、三公理审计。程序在5m44s无有效聚合后主动换用抽象参数（保留前16叶）；抽象收尾8.60s，gap cast4.42s，实际根消费者3.74s。后续巨大矩阵聚合优先通过抽象参数引理与显式实数 cast，不展开大数字表。
- D 参考/投影15模块、修订90项预算/曲率4×4中点18模块全部同锁实际验收；A₂数值分片正在运行。真 U/H₂/W 三源数值 Gram 全过核，W的实际真源误差、具名 `sharp_w_bound` 和原L₃平方算术也过核；不用较粗6.91替换原6.703768。
- 真实 H₂ 14叶通过（包括原 `SourceMem`），收尾 `ResidualOp` 在执行。若聚合过慢，候选抽象校正保留原真实 W A=1 与原 2⁻³⁸ residual entry，先拆校正、再同锁消费。
- 解析线：真实 C/A₂/D 的 Kronecker 范数与标量收缩已验，Kimi 的原实虚 packing、90项加权分解和显式 sharp 分项上界消费者已验。原 raw 到实际射线的系数绑定、三/五阶标量总界继续修复；MiniMax 真法向 shift 和二阶导数交独立修复。11:07 最新面板后 GLM-5.3-Flash 负责原 T₃/T₄ 真预测路径收缩。
- Cap2346 原 Row0Block0 的63个原加权整数、三原 mass 命题及独立消费实际过核，27分片闭包+入口独立审计28对象；原索引只加1。余27行排8批源候选，估计单槽158分钟，证明对称运输前不减少实际原条目。

证据：[真切向完整](../pursuits/mub6/notes/seed3-fine-tangent-complete-kernel-20261206.json) · [D数值](../pursuits/mub6/notes/seed3-sharp-d-numeric-kernel-20261206.json) · [修订90项数值](../pursuits/mub6/notes/seed3-sharp-physical-monomial-numeric-kernel-20261206.json) · [真实W及解析](../pursuits/mub6/notes/seed3-sharp-source-w-and-analytic-leaves-kernel-20261206.json) · [原质量行](../pursuits/mub6/notes/cap2346-row0block0-split-kernel-20261206.json) · [剩余批次源码](../pursuits/mub6/notes/cap2346-next-mass-batches-source-only-20261206.json)。

**11:13 实际验证增量。** H₂ 的原物理残差、原 normal correction、gap 及最终 `actual_hessian_error` 已全部 19/19 通过；抽象校正路线最后5.85s。完整解析联合包13/13实际退出0，含 `paramCurve_c`、`paramCurve_a2`、`normalCurve_d_zero`、`weighted_third_bound`、`weighted_fifth_bound`、`normal_first_difference_bound`、`normal_second_bound`；原 physical input 的两具名模块退出0。现执真实90项 physicalCheck、原C entry、真源范数和 source binding 四线中的三个本机并行位，另一位 Seed2 物理行68/757。A₂数值15/15已验证，T₃/T₄仍需数字误差及实际导数收缩。 [H₂回执](../pursuits/mub6/notes/seed3-fine-hessian-complete-kernel-20261206.json) · [解析联合](../pursuits/mub6/notes/seed3-sharp-analytic-joint-kernel-20261206.json) · [A₂数字](../pursuits/mub6/notes/seed3-sharp-a2-numeric-kernel-20261206.json)。

### 11:30 真实 monomial 与原带权球冠路径（2026-12-06）

- **Seed3**：4实际物理源模块齐，真 U/H₂/X 范数、原 C/A₂/D 源绑定；90项全部35模块同锁实际跟原 H/W/U/H₂ 盒，最后 consumer `physical_bounds`；真射线消费者 `sharp_third_physical`、`sharp_fifth_physical`；完全原 r/τ/n 下 `sharpBudget.passes` 及真实源 `F`/`lineJet` 对齐全实际通过。T₃/T₄数字24模块通过，五类数字层齐。C原2,520条目检查与真条目已过核，原聚合CPU 5m04主动拆分，raw dependent width 强制显式维数再试；A₂物理原行已单独启动。
- **带权17帽**：全为 original polynomial（8 opposite/9 mixed）。`plan_seed3_weighted_physical_targets.py` 使用同一原 atlas 的16个真实目标读出 C=Mth⁻¹ L X 及已计划真实张量误差，在有理中点和整数 Gram 上重算 CW、AH₂、C×五原张量、90项加权幅值。全部17严格数值裕量约4.5085e-6..1.74772e-5。145个候选保留原 cap/group/target、原置换/共轭/winding 与原读出矩阵；矩阵乘积实核、目标真实图绑定、原5×5 PSD与两侧 orientation 独立待证。已准备输出加权范数运输、补零范数等价、MiniMax 原 T0 根积分源码。不可拿数值预算代替实际转移。
- **Seed2 StageC**：原连续 [0,72) 同锁具名内核通过，51,948原对（828前驱+1组合）；下一 [72,96) 3/24行实际，75/757 累计。新原区间同图同锁不重算。
- **FlexGate**：11:20:59最新 normal/5h paced balanced 面板；GLM 原 T₃/T₄ 候选错误拒收，独立6源及高斯整数递推回归已准备。MiniMax-M4 原带权根积分真实候选返回待验。当前主机4槽共享中，不在同树启动第二writer。

证据：[真实源](../pursuits/mub6/notes/seed3-sharp-true-inputs-kernel-20261206.json) · [完整物理90项](../pursuits/mub6/notes/seed3-sharp-physical-monomial-complete-kernel-20261206.json) · [整球前驱](../pursuits/mub6/notes/seed3-sharp-graph-ingredients-kernel-20261206.json) · [C条目叶](../pursuits/mub6/notes/seed3-sharp-c-physical-entry-leaves-kernel-20261206.json) · [17原帽数值预检](../pursuits/mub6/notes/seed3-weighted-physical-targets-preflight-20261206.json) · [连续72行](../pursuits/mub6/notes/seed2-optimized-first72-20261206.md)。

### 2026-12-06 11:48：原图接口与真 C 边界

- C 完整36模块同锁真实通过；显式 `trueRawC : Matrix (Fin 30) (Fin 84) ℝ` 抽出 dependent width 后，最终规范左逆原投影界 4.95 秒通过。保留失败与源码摘要，后续 D/A₂/T₃/T₄ 采用相同分层（Checks、TrueEntry、RawError、RefOp、Physical）。
- 原 T₃/T₄ 解析 raw 射线4模块实际通过。原 source graph 两个具名声明同锁在8GiB通过，实际 Gram root 与原相位映射保留；只要没有 `jacBound` 和 `resBound` 的真实消费者，不得计作完整图。D 使用原全441列的精确对称等式，单块列对比避免一次性4GiB内存失败，全部21列对称块及运输模块实际过核，逐行仍需验；T₃/T₄ 对称性候选尚待实核。
- 带权乘积135源码、原 cap1/G12目标读出4源码系正向预检；全部16组原读出乘积、17帽严格数值裕量及真实代表上的带权积分/PSD/两侧符号分别验收。GLM-5.3 11:42 面板授权后实际调度，初始 shell 工具错误已记录，后续工具有输出，结果尚待验证。
- Seed2原连续72行证书已发布，下一块累计[72,84) 12行通过；独立继续而不重跑。共享池按4CPU/24GiB保留单writer；图槽释放后先验真实法向方向候选。

[真实C](../pursuits/mub6/notes/seed3-sharp-c-physical-complete-kernel-20261206.json) · [预测射线](../pursuits/mub6/notes/seed3-sharp-predictor-raw-line-kernel-20261206.json) · [条件原图](../pursuits/mub6/notes/seed3-sharp-conditional-source-graph-kernel-20261206.json) · [乘积/对称候选](../pursuits/mub6/notes/seed3-weighted-products-and-predictor-symmetry-source-only-20261206.json)。

### 2026-12-06 12:01：实际射线、方向与原预测张量对称

- C 射线三个模块及独立实际导入审计（原 CPhysical、原 raw-line）核验成功；原 C 预算及任意输入方向、单位方向均具名。真实相位/方向的5模块，包括原真实规范左逆导数在中心等于恒等、物理法向两阶方向界、全参数/法向闭球条件 CLM 上界，实际全部过核；只剩实际 D/A₂、已真验三阶 monomial 的组合，并需绑定 `trueEquation`。
- T₃/T₄ 独立 MiniMax-M4 候选返回（11:50 面板），修复了源等式但漏一个 T₃ 分支；本地补齐 RBall 精确全部 midpoint/radius 对称和 monomial 通用运输，严格 linter 通过，标准三公理。精确原 inputBox h₂ 对称、T₃原16个数值对称块及 `T3Transport` 同锁通过；原行核验中。T₄全86模块待执行。分组 index 用原 Fin 等价，完整有序索引仍保留。
- 16组原乘积先选 G12（原 cap1/目标3）。现有真实原 C 再证明相对 40-bit 参考的算子误差而非单纯 norm，确切数值误差等于原 `roundError+cFrob*(projError+1.41*rawError+1e-9*rawNorm)`。原32模块首组 setup（9658个同锁 import families）待独立验证，严禁把有理预检算已证球冠。
- 原 Seed2 [72,92) 新20行已实际通过，当前 Row092；D 原10行、A₂原15行。原 graph 依赖整体原 C1，峰值约7GiB；残差/图级消费者以8GiB资源门运行。子任务自带池准入时不要外套同一准入，避免双租约。

[C射线](../pursuits/mub6/notes/seed3-sharp-c-ray-actual-kernel-20261206.json) · [相位方向](../pursuits/mub6/notes/seed3-sharp-phase-directions-kernel-20261206.json) · [预测张量对称](../pursuits/mub6/notes/seed3-sharp-predictor-box-symmetry-kernel-20261206.json) · [G12候选](../pursuits/mub6/notes/seed3-weighted-first-g12-source-only-20261206.json)。

### 2026-12-06 12:22：真原 T₃ 与原残差接口

- 原 T₃ 54/54 个完整模块实际退出0，1920原物理 entries 位于同一完整 ordered 原索引；真投影界。T₄原50个前驱实际通过，初始 T4Transport 4GiB interpreter memory_exception 返回134，time 的 signal exit=0 不采信；8GiB实际核验运输后开始原全行。
- 原残差 conditional initially imported full SourceGraph cold I/O（8GiB，108s wall/3s CPU），发现缺原 `rationalPoint` scope 后独立用相同原 `GenericPhysicalRay.F` 与已验 Budget/Predictor/Monomial/SourceCoordinates 绑定，实际 7.43s 退出0。其两个原算子输入不是新公理。原 T₃ 已满足；T₄待。图级最终仍需原图真实 Jacobian+residual；已写本地真实 F Jac 条件候选，依赖剩余 D/A₂。
- 带权 G12 原矩阵 op/Error、实际 CW 与 T₃、真相位幅值 pad 等距及 Jacobian 输出方向差值，55模块同锁源码候选。独立有理核对16×90个原物理幅值及全零负例，仍不能替代 Lean。实际 cap1原5×5 reference PSD 和 perturbation、两侧 source sign 分开验。
- Seed2 完整 [0,96) 68,112 原对同锁具名组合，1214个节点；[96,120) 物理执行。多 Agent 真实共享 Key 为 FlexGate v`a99bf49` 紧迫队列，两条 GLM-5.3 worker 选同一 `zhangsiyi`，并发日志分别1/2，隔离 scratch/workspace；没有把外部生成源码视为内核成功。每5–10min刷新额度并正确识别同Key共享槽，不按模型重复计数。

[T₃物理](../pursuits/mub6/notes/seed3-sharp-t3-physical-complete-kernel-20261206.json) · [残差条件](../pursuits/mub6/notes/seed3-sharp-conditional-residual-kernel-20261206.json) · [带权幅值有理预检](../pursuits/mub6/notes/seed3-weighted-amp-actual-reference-preflight-20261206.json) · [带权G12](../pursuits/mub6/notes/seed3-weighted-g12-amplitude-and-transport-source-only-20261206.json) · [Seed2整96](../pursuits/mub6/notes/seed2-optimized-first96-kernel-20261206.json)。

### 2026-12-06 12:37：原 D、Jacobian 与带权实际 C

- 原 D 完整59个模块，13230原有序 entries 和真 W·D 算子界全部实际通过。原 F 的 Jacobian 条件模块（C/p3 真已验、D/A₂ 显式物理输入）实际通过，和原残差同一 F、同一 Budget；只缺 A₂ 和 T₄ 即可尝试完整原图。最终图源码单独8GiB，让实际数学消费者不再重复导入大 C1 图。
- G12 已有14实际模块：`WeightedProjectedTransport`、`WeightedPad`、`WeightedRootIntegral`、`WeightedRatMass`、`WeightedJacobianTransport` 及真实源 C、原有理 frame/readout/row binding、原 C product、真实 `true_weighted_C`。原有理 cap 表仍不算真实图。AH₂/CW/其余张量和幅值队列运行；带权 normal slice 的实际导数及 root integral 组合候选已出，待核验。首次失败的 reserved to/axiom、Fin.natAdd linter、B' 未显式、双 Fin decidability 与 Rat.cast 均保留。
- G12 同组 cap1、31 有独立原5×5参考端点、真实系数扰动预算和目标方向签名候选；非自环带绕数 G40/cap11 原最低裕量路线独立源码开发。全图、各目标真实 `ChartMatches`、`LocalMethod` 和 cap transfer 仍须各自真实验收。
- Seed2 102/757 原行，新的 [96,102) 3,951 原对。新 FlexGate 同一 Key 两模型会话仍严格按原模型名和共享 slot 验证，本地4CPU/24GiB 池独立。

[D完整](../pursuits/mub6/notes/seed3-sharp-d-physical-complete-kernel-20261206.json) · [原 Jacobian](../pursuits/mub6/notes/seed3-sharp-conditional-jacobian-kernel-20261206.json) · [G12真C](../pursuits/mub6/notes/seed3-weighted-g12-true-c-and-transport-kernel-20261206.json)。

### 2026-12-06 12:55：原 Seed3 严格整球源图已核验

- A₂ 原全部 10,080 个有序物理条目 36/36 个模块，T₄ 原全部7,680个有序条目86/86个模块（1,050实算、6,630精确运输）。真实投影界均保留原 (W)、原 raw 张量以及原根盒误差。此前 C、D、T₃ 已验，至此五个真算子全部完成。
- 原实际 F 的 `jacBound` 和 `resBound` 各自同锁通过，唯一局部条件仍是原 h/v 盒、相应 flatness/Gram 和参数/法向球 membership；所需真实算子不再作为输入。重新使用原 `sourceTheta`、`sourceMatrix` 逐字相同的定义、原物理 germ 及原投影消项，轻量图模块 `MUB6Joint.Seed3SharpGraphLight.original_source_graph` 实际退出0，59.91秒，peak 3,237,140KiB，三标准公理。先前重导入 C1 的原终端进程因已有语义相同的轻量路径而主动退役，未把退役过程计成功。图结论包含原闭参数球的连续性、内开球解析、严格原法向球、实际 flatness/Gram/phase readout；不等价于 Stage-C 局部排除或任何全局帽覆盖。
- G12 带权链的47个可达实际模块收讫，含90个原 ordered monomial 幅值、真实 CW、T₃ 和 C，原七个 Gram 数字界与原有理预算。AH₂ 使用明确类型的 `flatRows` 绑定重试。D 八 GiB 原长判定仍在执行；为 D/A₂/T₄ 准备独立逐列块模块（26/21/21，源码而非已过核），只以真实原参考列的全称等式完成聚合。16组1,920个原读出中点源码单独归档。两个实际 FlexGate 1251 任务使用 GLM-5.3 和 GLM-5.3-flash、临期账户 `zhangsiyi` 与 `zhouqi`；前者触发3并发槽满。外部候选逐项独立检验。
- 下一并行调度：Seed3 Stage-C 真27几何源模块独立 audit 修复后运行，随后原744个标签/窗证书；G12真带权 AH₂/D/A₂/T₄ 与三/五阶/零阶/T0，cap1/G12 原球冠真实读出、端点及双重符号，最终合并真实 transfer；Seed2 [96,120) 主线保持独立 [144,168) 可追加，当前累计109/757原行。不把新图、PSD、端点预检视为全局完成。

[原整球图](../pursuits/mub6/notes/seed3-sharp-original-whole-graph-kernel-20261206.json) · [A₂](../pursuits/mub6/notes/seed3-sharp-a2-physical-complete-kernel-20261206.json) · [T₄](../pursuits/mub6/notes/seed3-sharp-t4-physical-complete-kernel-20261206.json) · [真实 Jacobian](../pursuits/mub6/notes/seed3-sharp-physical-jacobian-complete-kernel-20261206.json) · [真实残差](../pursuits/mub6/notes/seed3-sharp-physical-residual-complete-kernel-20261206.json) · [G12实际带权](../pursuits/mub6/notes/seed3-weighted-g12-amp-cw-t3-kernel-20261206.json) · [16组中点候选](../pursuits/mub6/notes/seed3-weighted-amp-midpoint-fast-source-only-20261206.json)。

12:58 增补：G12 `true_weighted_AH2` 实际退出0，73.30秒，明确 `flatRows` 保留原36×16物理 Hessian 及原 A 的4×36乘法。Stage-C 的 Data、Tangent、Labels 实际生成且独立导入审计全部成功；尚无整窗或 LocalMethod 声称。G12三/五阶与法向解析3模块已完成依赖准入复查（缺失0），待8GiB资源。 [AH₂](../pursuits/mub6/notes/seed3-weighted-g12-true-ah2-kernel-20261206.json) · [Stage-C公共](../pursuits/mub6/notes/seed3-stagec-common-kernel-20261206.json)。

### 2026-12-06 13:09：G12真实D和高阶解析、缺失保留球覆盖新批次

- 原 G12 的 D 精确9,261原参考条目、原四行加权乘积、真误差和 `true_weighted_D` 四模块均实际退出0，留存8GiB长判定与原物理绑定回执。G12 的原三/五阶射线、法向一阶位移差和二阶全时刻消费者及独立导入审计全部实际退出0（8.57、5.63、12.28秒）。原 D 条件消费者使用原D矩阵及两个独立法向方向，现D实例已独立验证。通用 `WeightedTubeRoot.weighted_root_from_jets`（具原21输出方程）实际8.45秒通过；T0仍须原残差、零阶 C/A₂、T₄ 等实际实例化。
- G12 A₂ 原参考 `List.ofFn` 直接绑定原已验 numerator，6.05秒退出0，不重复大表9261项等式。原四行乘积质量值拆为独立整数列块，每个块由原始原 numerator、原C读出和原新 Gram numerator 精确再算，4个完整原 rowMass 总和保持不变。A₂ 4GiB整行和较高42列块出现解释器内存终止134，修复 `dite_eq_left` 后1CPU/8GiB分块运行；实际只计已有完整块。T4 同法候选。cap1 tight gauge 原 graph/RepO/Taylor/OriginalCap 源码候选与 G12 light chart 真 AH2 消费者分离，后者运行中。
- 13:00 刷新7个去重槽，真实 GLM-5.3 和 GLM-5.3-flash 外部审查两线：直接参考 `List.ofFn` 的 `rfl` 修复、原几何 ParOK 20标量+12层条件及 Bins 导入核对。几何替代 pilot 与原 Input 冷加载高度重复，主动退役两线中后启动的 pilot，保留实际原几何27模块进程；没有把退役当内核通过。Seed2 新增至116/757原行。
- 新增全局覆盖线：固定 selected manifest 的原2775 seed/1 edge，排除18个不在闭合集的原编号与原已经有历史 coverage 的编号，精确得到677个缺历史覆盖的保留 seed，选择首4个缺号与源量最小20个。原24记录重新生成122个生产源码，1,413极点，所有 source digest 与原固化 inventory 一致；已核验目标锁的同一 generic polar 对象来源和五角色散列，按原 record 隔离逐模块重放、独立导入 `sphereCovered` 且只接受三标准公理。此批源候选等待4GiB槽，当前0个新增实际球覆盖；边球仍缺失。

[真D](../pursuits/mub6/notes/seed3-weighted-g12-true-d-kernel-20261206.json) · [根积分](../pursuits/mub6/notes/seed3-weighted-tube-root-integral-kernel-20261206.json) · [真实解析三模块](../pursuits/mub6/notes/seed3-weighted-g12-analytic-jets-kernel-20261206.json) · [全域24原覆盖候选](../pursuits/mub6/notes/selected-missing-polar-24-source-preflight-20261206.json)。

13:11 增补：原 G12 Light Roots/AH₂/Audit 三模块分别23.43/12.74/13.05秒实际退出0，标准三公理、确认未打开旧大 C1/SourceGraph/Root。原 A₂ weighted row0 的全部336列已通过真实分块聚合；其余3行继续。Stage-C 原 ordinary_parameters 实际独立审计完成；OperatorRadii 运行。G12 zero-jets 采用4GiB可配置准入，cgroup 和 Lean 内存参数记录不省略。[LightChart](../pursuits/mub6/notes/seed3-g12-light-chart-root-ah2-kernel-20261206.json)。

### 2026-12-06 13:21：原 Stage-C 27 几何模块和加权条件根界

- Seed3 27/27 几何源码在同一实际锁下完成逐模块编译及独立导入/公理审计，原 `NoFourMUBs.KernelAtlas.Seed3Geometry.source_at_published` 末端真实对象通过标准三公理。此前冷导入的 `BoundOrdinaryParams` 完成，后续其余模块按原 DAG 通过。该消费者仍含原144窗口全部通过的条件，未闭 LocalMethod。新原窗口 runner 从实际 Common 和 physical-compatible Numerics 四角色映射构建，按原 trace/源表/96-bit提示逐项独立准入；0000 正在逐Part跑核。原744标签物理捕获独立 runner 候选保留原277,140全上三角有序对（744×745/2），尚未捕获。
- 原 G12 条件 T0 五模块实际退出0，包括 `padded_c_raw`、`padded_a2_raw`、真 C 的 p1、p2 条件及独立导入审核与 `normal_root_of_three_operators`。在4GiB、独立方向明确长度等式和确定尺寸矩阵 defeq 下通过；每条实际编译 setup 冻结到运行回执目录。原加权残差运输与 core 两模块实际通过，保留原 T3/T4 和实际 L5，具体 T4 实例仍未有。现 T0 setup 读取独立真 D 实际回执，并用已验 LightChart.actual_root_from_gram（相同实际 h/v/q）取代旧重图；只余真 A₂、T₄。A₂ 第四行末块、T₄ 独立8GiB块验证；两者都不提前计完成。
- 同锁 Seed2 [0,120) 83,700 原对连续证明通过并已归档；[120,144) 开始。cap1 25 源模块 replay DAG 已准备，22项当前在其私有前驱通过后可跑；末端等原 T0 真物理对象。外部真实 FlexGate 13:12 实际调度 GLM-5.3 (zhangsiyi) 与 K3.1-pro (gsj)。首 worker 超出静态任务范围尝试无租约 Lean，已仅终止其自身进程组，保留原日志，不计任何外部 Lean 结果；K3继续只读原数学内容的源码审查。下一个可用槽交原 cap 或24个缺覆盖保留记录，仍保留原全部目标。
 
[Stage-C 27](../pursuits/mub6/notes/seed3-stagec-geometry-27-kernel-20261206.json) · [条件T0和零阶](../pursuits/mub6/notes/seed3-weighted-g12-conditional-t0-zero-jets-kernel-20261206.json) · [条件残差](../pursuits/mub6/notes/seed3-weighted-g12-conditional-residual-kernel-20261206.json) · [Seed2前120](../pursuits/mub6/notes/seed2-optimized-first120-kernel-20261206.json)。

13:23 增补：G12 A₂ 42/42 模块完整实际通过，32个原质量分块与四行聚合保持原4×336乘积；Exact List.ofFn 原21×336列绑定和真物理误差运输及 `true_weighted_A2` 实际退出0。T4 已完成原首乘积行，继续余3行。cap1 TightGraphAudit 私有核验启动。 [真A₂](../pursuits/mub6/notes/seed3-weighted-g12-true-a2-kernel-20261206.json)。

### 2026-12-06 13:34：所有 G12 真带权算子、原紧实提升、原首窗和新全域极覆盖

- G12 真 T4 42/42 模块实际通过，21×256原参考、4×256原带权积、32个独立原质量块与真物理误差绑定。全部真加权物理算子及原幅值已具备，T0末端准入缺失0。首次实际 T0Physical 的真 `actual_normal_root` 已展开且标准公理，原 readout 转换仅有 linter/剩余 defeq；改两行 `rw` / `rfl` 后正式复验。共享资源首次准入被另一研究线占用，等待同队列而不越权强行启动。
- cap1 保留同一原实相位 tight 2⁻³⁵ 和原 h/v root、q/f、两个源中心侧符号；CenterData、Center、TightGraph、TightGraphAudit 4实际退出0、独立真根/AH₂消费者三公理，修复先有理 dephase 后转换实数的真实源相位。Action 私有18节点线正在实际运行，尚非原 cap1 transfer。
- 第一个原窗口0000 独立实际通过14模块及12第三层根，前9根4GiB、其后 Part09 内核内存失败，保留已有对象改8GiB重新核验最后3根、根及独立 audit。末端公理仅propext。原 Stage-C 仍需余143窗及744原物理行。全744行原96-bit数值捕获已经启动，至402行、218,487有序上三角原对，原共同Data/T2Data/L2Data与已验原源摘要一致；不把捕获算作物理行内核结果。
- 原全局闭合集新2个缺失保留 source sphere（Seed2725、Seed2752）实际独立核验 `sphereCovered`，10个原源模块63原极点；历史原 inventory 精确、实际五角色和独立 audit 通过。24个试点412原槽 exact locator、源/真目标半径分开核对（205槽不同），两个原安装绑定 audit 源码缺项0，下一可用4GiB槽执行。为剩余677索引的原源库存编排扩展生成器；Fourier edge 120,258原极点、19,611原帽、2,036原源模块另做内存安全源分片，不简化原范围。
- Seed2 [0,120) 连续83700对，新增至126原行。17个带权原目标的第2组 G40 非自环 cap11→501 正在采用已验G12的精确物理模板生成源码；暂无新G40内核证明。真正 K3.1-pro 静态数学复核完成，确认原整根21维零点与加权积分，局部 scope 修补已独立由本机核验；13:32刷新面板2个去重空槽，下一次准入发出退出3，按实时准入暂停，不绕过额度。
 
[真T₄](../pursuits/mub6/notes/seed3-weighted-g12-true-t4-kernel-20261206.json) · [原tight图](../pursuits/mub6/notes/seed3-cap1-tight-original-graph-kernel-20261206.json) · [首窗0000](../pursuits/mub6/notes/seed3-window0000-original-kernel-20261206.json) · [全域新覆盖2](../pursuits/mub6/notes/selected-missing-polar-first-two-kernel-20261206.json)。

13:36 增补：G12 原 `actual_normal_root`、`strict_graph_root` 实际完成（4.60/13.46秒，3.1GiB，标准三公理），7实际模块合并，真实 A₂/D/T₄ 终端对象角色及摘要从实际 producer setup 精确核对，不再以独立真算子为假设。接下来 cap1 Action、GraphRepresentative/TaylorBinding 和真实 `OriginalCap`；另已启动 Seed2725 原槽绑定独立 audit。G40第2组41模块源候选同锁可重放，G12的40个已验前驱源经参数化逐字节复现。 [G12完整原T0](../pursuits/mub6/notes/seed3-weighted-g12-original-t0-complete-kernel-20261206.json)。

### 2026-12-06 13:45：原物理数值捕获完成，球冠与末端同源图绑定分线

- Seed3 原744行、277,140上三角原对的96-bit数值捕获完整，原 Data/T2Data/L2Data 与原 Input 源锁一致；原始实际图 O+265/−0、U+445/−12，独立重求色一轮406个 mask。原111模块着色进程单独在池中运行，不能替代744个原物理行；敏感的原行0独立4GiB pilot 已备，另一分支正尝试保守超图，仅允许增加原保留边并逐提示核验。
- cap31 与 cap1 同原 G12、目标回到 Seed3；复核 cap31 的两端5×5 PSD/10个正主子式、20真实系数区间、84原共享 trace 的数据未变化，Center 实际修复后重新记录源锁。新增3个候选连接原 cap31 局部帽心、实际 physicalK、共用 tight 图与真实 G12 T0；先核验 cap1 公用代数，再同步并实际核验 cap31 的 Action、TaylorBinding、OriginalCap 和独立原索引消费者。仍依赖原 LocalMethod，不能计为已闭合 cap。
- 原 edge0 的120,258顶点/19,611个原T1帽，按15,033个原8行窗口无遗漏划分；实际端点邻接绑定源试点头/尾共22个独立模块依赖（六原顶点片、706顶点精确重算）。待池可用后先核验 TailChunkBind 9模块4GiB，随后补全其余934片并对官方2036文件完整指纹，再按实际峰值分配 Tables/Proof/Result；外部目标球框与真实转移不能由稀疏试点替代。
- 其他实际工作：Seed2 [120,144) 已通过前12原行；cap1 PhysicalReadout 与 Seed2725 原绑定目前均为冷导入、真实进程仍运行。两个跨模型 FlexGate 静态复核（GLM-5.3/Flash）已实际准入，仅限指定源码，不启动 Lean。

[原744数值捕获](../pursuits/mub6/notes/seed3-physical-96bit-complete-capture-20261206.json) · [cap31绑定候选](../pursuits/mub6/notes/seed3-cap31-original-binding-source-20261206.json)。

13:50 扩展：G40 D/A₂/T₄ 原量化产品的130源候选（其中100独立原质量分块，公共 Reference/Error 复用），全部16原组 dry regression；G12源逐文件 byte regression 通过。精确原 4×(441+336+256) 乘积质量与物理预算验证，G40待实际构建及 zero jets/T0 绑定。GLM-5.3 与 GLM-5.3-Flash 实际外部双模型复核均退出0，按实际源确认零 winding 后的 `add_zero` 不存在，准备 source-only 补丁而不覆盖当前运行 DAG。[原组扩展](../pursuits/mub6/notes/seed3-weighted-g40-full-operator-source-20261206.json) · [外部实际执行](../pursuits/mub6/notes/seed3-g12-cap-taylor-flexgate-static-review-20261206.json)。

13:54 实际结果：原 Seed3 116着色模块全部退出0，独立 `PhysicalColor.no_two_six` 公理审计仅 propext/Classical.choice/Quot.sound；所有实际 source/setup/object/log SHA 独立读回吻合原完整数值图。下一物理核验使用精确独立保守超图，成本加权增边将55,600 joint检查降至36,911，保持原 kept 位并逐原提示校验；其首末行4个对象实际通过，四位绑定的 `cert.keepO/keepU` 投影 elaboration 修复后重新准入。G40 Readout 原目标501实际通过，继续真C及后续完整物理带权算子；cap1 `PhysicalReadout` 1200.40秒真实退出124、无OOM，分解最小 Core+Seed 原 readout/targetParameter/targetError 定义，最终仍消费原重定义桥与原语义证明。Edge末窗的原 canonical 数据不改，补齐工具链模块五文件角色后，私有 `WindowTransport` 的唯一 warningAsError 为弃用 `dif_pos`，换 `dite_eq_left` 后重新核验。 [116实际着色](../pursuits/mub6/notes/seed3-original-physical-color-kernel-20261206.json) · [G40实际读出](../pursuits/mub6/notes/seed3-weighted-g40-readout-kernel-20261206.json)。

### 2026-12-06 14:02：真实物理行、第二组真C及全域原Edge首尾窗口

- Seed3 保守超图 `PilotAudit.last_original_index` 6/6真实模块通过（原行743，1原上三角对，原 `BoundRows ... 743 744`，四O/U方向，独立三公理）；原744标签缓存、31组Data/31组Check/表/总绑定均待当前逐模块核验。此处不计其他743物理行或新全着色为已证。
- G40 当前原组 target501 的6个真C相关模块（Readout、Rows、ReadoutNorm、C、CProduct、TrueC）实际接受，保留相同真源H/21×30规范左逆和原组实际C。后续原169私有模块实际 root 目标候选以真实D/A₂/T₄、C/CW/AH₂/T₃、真实幅值和同原量化根装配，不把源准备当过核；后续cap11仍需实际 target501 chart、原方法和侧符号转移。
- Edge0000 `Tail.chunk_checked`、`Head.chunk_checked` 的22个互异前驱实际通过，标准三公理，实际首尾10原行均绑定被读的官方原 CapChunk/VertexChunk，包含实际跨片邻居。全940片数据恢复结束，独立 ridge 索引记录120258点/481032邻接/240516棱双邻。尚需全940片独立审核及官方2036文件指纹封存，之后全部原 Proof/结果和实际转移；优先局部原必要数据的稀疏 checked window，最后精确全局 Tables 运输，避免每叶重载全表。
- Seed2725的全`SelectedTargets` Row 单节点实际1200.60秒超时（124，未取得新对象），改用真实原 `SeedBatch2720` 的 `tags2725`/`RowClosed` 和 Core.Id 作为局部证据，在末端同全 `seedTags` 与 `seedTarget` 运输；保持原 source/target radius 分离。G12的原读出轻量Core/Seed实际运行中，通用真目标框架/中心约束的原动作、真offset等代数源候选已准备；最终必须实例化真实安装框架和原 `T1AffineTube` 语义参数桥。

[Seed3首原物理行](../pursuits/mub6/notes/seed3-conservative-first-original-row743-kernel-20261206.json) · [G40真C](../pursuits/mub6/notes/seed3-weighted-g40-true-c-kernel-20261206.json) · [Edge首尾实际](../pursuits/mub6/notes/edge0000-original-head-tail-chunk-kernel-20261206.json)。

14:07 原 Edge0000 全数据恢复正式通过：59批/940片实际全部重放和独立审核，完整原120258点/481032有向严格邻接/240516棱；原2036 Lean 文件总34266221字节及 SHA `5a09271ca787f363ad06660e0d03201a534353c0bf0645cf5b858775ea426e12` 完全吻合官方清单，两个发布目录逐文件均相等。源数据核验不计为已取得原 `Result.sphereCovered`。已实际验首尾10原行，其余120248原行必须全验；先 Core 与中间32原行分片，后930余组全部原窗口及最终全原Tables语义桥。对 cap1/31 生成独立 `PhysicalFrameLight`、泛化 T 原框架/中心 `G12.LightBinding` 与两帽的精确同真实 phaseAt TaylorSplit 候选；实际 light prerequisite 仍在核验。两次 GLM-5.3/Flash 真静态复核结果已留存，未声称新核验。 [完整 Edge 原源数据](../pursuits/mub6/notes/edge0000-original-full-source-recovery-20261206.json) · [轻源候选](../pursuits/mub6/notes/seed3-g12-light-original-coordinate-source-20261206.json) · [FlexGate复核](../pursuits/mub6/notes/mub6-flexgate-light-binding-static-review-20261206.json)。

### 2026-12-06 14:16：连续原144物理行与全域可恢复队列

- Seed2 [0,144) 原连续装配实际退出0、标准三公理，98,712原对，已公开具名回执与1,959模块源码包；[144,168) 重新独立准入4GiB writer，实际最初原行144完整613对。连续下一段必须使用原两树对象准确桥接。
- EdgeSparse Core 的数学定理打印 [propext, Quot.sound]，首试仅六处 `if_pos/if_neg` 过时触发严格 lint；改 `ite_eq_left/ite_eq_right` 后 source/setup 已准备，仍待实际 acceptance；全940组生成器可按32原行窗口逐批恢复，官方文件保持不变。全表终点仍为原 120,258 条行及原 19,611 cap 转移；依赖全表的语义桥只在末端。
- Seed2725/2752 轻量源端 23原槽位、原不同几何同标签、混合半径静态及独立负控通过，局部每支真实2原选定模块，最终8GiB仅一次全局索引桥。其余653缺原保留源的 checkpoint 恢复队列精确含4,641原Lean文件、45,783,681原字节；源接纳逐原记录 atomically 出具，不跨队列覆盖正在核验的对象。
- G40 两个外部真实模型静态复核完成，独立核对3个带G12字样通用前驱原实际 source/object SHA，未读G12专属物理数字；base_mono 确为同原Seed3 r/u/beta，而 G40 C/D/A₂/T₃/T₄、L3/L3a/L5、T0 为原目标501自身。实际 G40 原其他算子和 root 仍待。
- 发现上游 `NoFourMUBs.Basic`/`Lib.Hadamard` 都 import Mathlib 全集，轻量 Core 线路仍有大冷I/O。新候选 `PureCorner` 仅导入真实需要的 Mathlib 矩阵/三角/等价/精细 tactic，使用原 `I3=Fin3,I6=I3⊕I3`、原 `gphase/cornerD/cornerTheta`、原有理 lift 和显式真 M/theta；核验后仍需原真实 T1AffineTube 的四个 rfl 运输，不能取代物理图或原转移。

[Seed2原144](../pursuits/mub6/notes/seed2-optimized-first144-kernel-20261206.json) · [纯读出源](../pursuits/mub6/notes/generic-pure-original-corner-readout-source-20261206.json) · [双模型复核](../pursuits/mub6/notes/mub6-edge-sparse-g40-flexgate-review-20261206.json)。

14:20 原 Seed3 744-label cache 的64模块实际全部通过：31 Data/31 Check/Table/Binding，`binding_eq` 真原 `pack(labelData ...)` 全索引相等，标准三公理、峰值2,458,816KiB。物理行绑定与新保守图完整着色仍须另验，不将缓存当成 Stage C 完成。Edge 全域 source-only 稀疏可恢复 DAG 完整（940组、3759局部段、87层合并、4792私有源、5887总节点）；静态原邻接和源索引与官方全源逐项复核，实际中段pilot正在运行。原 LightT1Readout 的冷导入确实1200.72秒退出124，未取得新对象；新`PureCornerReadout`以精细Mathlib矩阵公式在实际池中核验，原最终桥保持不变。G40原15个幅值分片实际通过，其余算子/根仍待。 [Seed3缓存](../pursuits/mub6/notes/seed3-full-original-label-cache-kernel-20261206.json) · [Edge全稀疏队列](../pursuits/mub6/notes/edge0000-full-sparse-queue-source-20261206.json)。

14:22 增补：实际恢复所有677个缺失的保留普通源，4,763原Lean文件、46,318,171字节、132801顶点/29139帽，每个源文件名称/大小/原官方 SHA 独立复核；653个新增原源原子 checkpoint。源存在不等于 kernel `sphereCovered`，已有实际2记录，剩675必须验证。新两个稀疏真实局部绑定入口已实际准入。Edge中段[60192,60224) 的33个直接依赖加本身及原 WindowTransport 总35闭包完成，5 warm/30新，`G0470R032.valid` 公理仅propext/Quot.sound，原所有32行四方向有限核验与精确页键已证；最终全局 `Book.Fits`/原Tables仍待。纯原矩阵读出 `PureCorner.projected_normal` 工具链内核实际22.22秒、2,638,752KiB，实际 trace 禁止原atlas/全Mathlib导入并通过，真原I6、查找、目标绕数与有理lift公式被保留；最终原桥并真实实际参数运输必要。观察 G40 重跑Rows相同 source/setup/object SHA，但285个 Lake content-addressed artifact 仅 ctime 变化，原有严格重跑触发；已准备单独 pinned Lake 实际内容 hash 检查工具和5项判定负控，不修改正在运行的验证器，也不直接按 ctime 放行。 [677原源](../pursuits/mub6/notes/selected-all-missing-retained-677-original-source-20261206.json) · [Edge中段实际](../pursuits/mub6/notes/edge0000-original-middle32-sparse-kernel-20261206.json) · [纯矩阵实际](../pursuits/mub6/notes/generic-pure-original-corner-readout-kernel-20261206.json)。

14:24 资源性能验证：对原实际 G40.Rows 回执的21,653个 observed artifact，21,368个 stamp未变，285个只变ctime；使用固定 Lean 4.35.0 的 `Lake.computeBinFileHash` 对全部285个原 cache 路径读实际内容，完全吻合官方内容地址，实际6.62秒/552,848KiB、退出0，未将该验证自动应用现行 runner。后续安全复用需保持原直接物理输入SHA、实际对象SHA及 pinned工具链验证，非缓存路径和 size/inode/mtime 变化仍重新核验。 [实际缓存内容审计](../pursuits/mub6/notes/mub6-lake-immutable-metadata-audit-20261206.json)。

### 2026-12-06 14:40：原全局槽位、真实G40原算子及原纯物理框架

- Seed2725/2752 新8实际模块，两个独立8具名声明罩壳 audit、最终分别4声明标准三公理。原23槽真实球面 cap、tag、原全局 `seedTags`, `seedTarget` 与目标 radiusAt 同索引，`global_original_slot` 仍要求实际安装源半径等于发布值；实测 Global 独立8GiB准入13.56秒、2,649,272KiB，旧重型Row实际失败保留。此后必须接实际 SeedBallCert/wnorm 与原物理转移，不能把半径前提省略。
- 其余新增 Seed2757、2689、2714 原canonical sphereCovered 实际15模块且独立消费者，125原顶点，累计新5/677原记录。全677源已逐官方指纹恢复；45原批/29139原槽的 source-only expansion 可按需生成。正在制作独立 per-record replay/并行锁，避免一个全目录 writer。
- G40 原41模块全部实际过核，原12声明 typed OriginalAudit；真实 C/CW/AH2/T3/全部90幅值已绑定。原 D/A2/T4 只有 rounded 或数包，真物理三线（45/40/40私有模块）实际准入分离，G40 `TrueT4` 8GiB、条件 `WeightedT0Core` 4GiB 同时跑，完整RootAudit依旧需要真实D/A2/T4，原目标501实际目标转移需独立 chart。
- 17源模块覆盖16原带权组、17原帽的原数字读出：精确 M·A=L、A·X=C、原操作/完整排列/绕数；G12/G40与原36×21共同数据3模块已实核，真实 `exact_normal_increment` 先保留真实 M/frame与physical 条件。进一步实际 `PhysicalFrame.actual_normalLift` 直接绑定原冻结 normalColumn，`G12.original_source_parameter` 真原 SourceData.frame/theta 和可逆数据、同实际normalLift，已退出0（先失败缺 `NormalGram.lift` 原公式rfl，最小修复后验证）。后续 G12Affine 及 cap1/31原真 Taylor split 已源就绪；最终原 T1AffineTube 语义桥与真实图/Hessian/T0、原目标和原cap必须装配。
- G40.Rows 原历史回执实际严谨复用：原 source/setup/direct/ancestor/object SHA 逐项同新重编结果，285个仅ctime变化原Lake缓存对象读实际内容哈希匹配、当前stamp前后保持。新独立可选 revalidation runner 保存原证明和回执，不直接放行研究源变化或不同inode/mtime；保留现有活跃原runner。后续可避免重复冷读编译，不把缓存审计当新证明。

[原全槽](../pursuits/mub6/notes/selected-polar-two-original-global-slots-kernel-20261206.json) · [三原覆盖](../pursuits/mub6/notes/selected-polar-next-three-original-coverage-kernel-20261206.json) · [G40原41](../pursuits/mub6/notes/seed3-weighted-g40-original-41-kernel-20261206.json) · [真冻结框架](../pursuits/mub6/notes/seed3-pure-original-g12-physical-frame-kernel-20261206.json) · [原Taylor源](../pursuits/mub6/notes/seed3-pure-original-g12-cap-taylor-source-20261206.json) · [复用](../pursuits/mub6/notes/mub6-lake-immutable-reuse-actual-20261206.json)。

14:40 G40 原 `normal_root_of_three_operators` 条件四模块真实通过，27.33秒终点。仍需要真实原 D/A₂/T₄，T₄ 8GiB 原分块正在跑；不能计为原真T0完成。原 cap1 新纯坐标/真源仿射/Taylor 实际8GiB准入，后续真物理原转移独立审计。Kimi K3.1-Pro 与 GLM-5.3 实际两次外部静态审阅完成，只读源复核。 [条件T0](../pursuits/mub6/notes/seed3-weighted-g40-conditional-t0-kernel-20261206.json) · [FlexGate实际双复核](../pursuits/mub6/notes/mub6-pure-group-polar-semantic-flexgate-review-20261206.json)。

### 14:53 原真实 G12 双帽与并行验收

- 原 `G12.original_affine` 实际12.38秒；`Cap1.actual_split / Cap31.actual_split` 实际27.06/18.40秒，保留原 source theta/frame、原两个中心和原 Hessian。随后 `G12TaylorBounds` 实际25.88秒接回完全相等的原 `actualA`、原真 AH₂ 与真实原 strict graph T0。全部实际验收采用单 writer、4 CPU/24GiB 共享池、标准三公理、原 source/setup/object/direct/opened SHA 复核。新的原 T1 参数/原安装球等价 bridge 使用8GiB、2400s单模块上限，原物理 cap 仍待同图拟合、原几何/native signs 等，不得计作 complete transfer。
- 对677个原普通源的恢复队列使用 `selected-polar-original-queue-candidate/run.py index --strict`，实际报告5 covered / 672 remaining（5个原 donor逐物理角色和独立审计复核）；源/setup静态回归覆盖5440精确槽、按原索引分 lane 并按记录跨进程锁。待空槽运行 `python3 -B run.py run --lane 0 --lanes 2 --limit 1 --memory-mib 4096`，lane 1 同法。不给新队列重复认领已有结果，不把 setup-only 当内核；两原安装球 `boundary_of_physical` 私有5节点也仅 source/setup ready。
- G40 真T4原前两行16分块与聚合均已真实通过，余16分块和实际 TrueT4/TrueD/TrueA2/P1、P2、Residual/T0 的原根装配继续。Seed3 已验原物理绑定行0/1/2/743，首24行运行；Seed2 [144,168) 尚未完成，待集合原连续证明。
- FlexGate 最新14:44:43面板顶层有5个可用槽，`zhangsiyi` 三共享槽全忙；实际 GLM-5.3 / GLM-5.3-flash 两次静态复核由同一 `zhouqi` Key 准入并退出0，另有 GLM-5.3 原StageC吞吐复核。所有外部审阅结果只作为候选建议，不替代内核。

[原仿射](../pursuits/mub6/notes/seed3-pure-original-g12-affine-kernel-20261206.json) · [两帽Taylor实际](../pursuits/mub6/notes/seed3-pure-original-g12-cap1-cap31-taylor-kernel-20261206.json) · [真AH₂/T0](../pursuits/mub6/notes/seed3-pure-original-g12-cap-hessian-root-bounds-kernel-20261206.json) · [677原队列](../pursuits/mub6/notes/selected-polar-original-replay-queue-source-20261206.json) · [原安装语义源](../pursuits/mub6/notes/selected-polar-two-installed-original-semantic-source-20261206.json) · [共享Key实际复核](../pursuits/mub6/notes/mub6-g12-g40-flexgate-shared-key-review-20261206.json)。

### 15:10 连续物理行、单进程对照与真实 Fourier 方法

- Seed2 的 [0,168) 原 (113,148) 个原对在跨树具名 `CrossLane.through168` 中实际通过，标准三公理。下一独立原[168,192) 的351 setup 与36,336次原 hint 求值已复核，未进入内核；不要覆盖任何在跑 lane。
- Seed3 原 Row000 64对单kernel判定实测23.12秒（旧4×16 19.44秒）；整行融合保留47个原16对段和四原图位，200.85秒/2,197,416KiB、原14模块合计212.65秒。异负载墙钟仅作实测记录，不能把同原744对再计为新行；融合的实际潜力是减少导入/准入次数。后续独立原[24,48)使用单 writer、相同原缓存+原图，单行pilot通过才续跑。既有[0,24)不变。
- 真 G12 同一锚图联结两个原帽的拟合、原 plane/Gram/rim 和真实 AH₂/T0，先验证共同模型与每帽有限项，再做同 `AnchoredFamily` 的 strict target norm。不能将 `AnchoredFamily` 强制认作独立的 `Chart`。原 Lean `G12OriginalTubeBridge` 还在冷导入；六个原上游 `import Mathlib` 模块精细依赖裁剪是候选优化，须在私有全声明不改的同锁树复验，不能靠替换实体证明减少原类型。
- 97 个原 Fourier methods 的25组实际源/object摘要已与同锁旧回执逐组核对，144个原 `ReplayRoots.all_roots` 实际根亦验，110个重合物理角色 SHA 完全相同。单提交候选 `All97Methods.lean` 明确每组真实索引和 LocalMethod 类型；需独立8GiB跑一次，C1/原 cap 物理 transfer/Edge/global 仍未闭合。
- FlexGate 按仓库规定 paced+balanced 最新15:05:22面板；MiniMax M4/main 与 MiniMax-M3.1-Flash/tmy 两个真实外部 worker 同时审阅原 Mathlib import-only 优化。外部 GLM G40 错误缩放与类型建议不采纳，保留审计。原 G40 mRef/实际 chart501 center 原精确有理计算 (M offset0=-theta, M offsetPi=2winding) 已等值复核。

[Seed2原168](../pursuits/mub6/notes/seed2-optimized-first168-kernel-20261206.json) · [融合整行](../pursuits/mub6/notes/seed3-stagec-fused-row-original-kernel-20261206.json) · [两帽几何](../pursuits/mub6/notes/seed3-pure-g12-two-cap-geometry-source-20261206.json) · [97方法源](../pursuits/mub6/notes/selected-fourier-all97-localmethod-source-20261206.json) · [G40独立审阅审计](../pursuits/mub6/notes/seed3-g40-target501-flexgate-review-audited-20261206.json)。

15:12 真 `G12FitModel.true_fit` 19.82秒内核过核；原两帽的40个有限盒和同锚闭合仍独立核验。16个同图闭合 setup 已按实际真拟合对象重新封存。MiniMax M4 真实调用429，无成果归入；最新15:12:38 paced+balanced 面板重新调度 Kimi 独立复核。原大 umbrella 直接/本地源闭包初检为100个文件、7个原 `import Mathlib`，含额外 Step1.Common；仍需定位缺失原 shell hcover 源和真实 Lean 验收。[实际拟合模型](../pursuits/mub6/notes/seed3-pure-g12-affine-fit-model-kernel-20261206.json)。

### 15:28 实核同图拟合、四阶物理算子和原模块依赖裁剪

- G12 两帽40个真实系数盒和同一原图的5个模块实际通过（11个独立声明三公理验收）。原同锚正常根以及 cap1 原几何、LDL/µ、rim 已过核；独立的严格目标范数、cap31几何、原两侧和 SeedTargetEHolds 尚待。19个同图侧签名、4个末端原cap接口仅源码。不可拼两个独立图存在见证。
- G40 TrueT4 原40私有模块、原32质量块、四整行全部过核，随后 true residual 两模块实际通过。剩 TrueA2（现原块在跑）、TrueD、真实根消费者和原 cap11 转移。
- Seed3 原首24行续跑记录保留原 admission exit2；更改只涉及300秒池等待和已核实的缓存重验，不改原统计。现行0–9、743实际通过。独立[24,48) 原49节点准备完毕；先按真实4GiB准入试验 Row024 的720原对。
- 原 Lib.Hadamard、Basic 两个私有入口仅变精细 import，实际26.00/10.98秒，直接读两组原/新 .olean 并比较22/11个所有自有声明和非 theorem value，结果0 mismatch，禁止的 umbrella 实际未打开。原历史正文保持，Hadamard 试验特定 style lint exemption 显式保留；独立公理重新审计 pending。下游原对象仍须对新环境的所有 used constants 和完整 proof term 重新验收，候选用 Lean 内建 Kernel.Environment.replay 做 raw .olean proof kernel 重验而非只比较 setup。Step1.Common 的7严格源配方未运行。
- 最新 FlexGate 15:22:36 paced+balanced；新实际 MiniMax M4/ywj、GLM-5.3/main 承担全原域C1/转移扩展规划。外部模型证据仅作候选，必须维护原2757/Edge/117132槽语义和真实安装证书。

[两帽原拟合](../pursuits/mub6/notes/seed3-pure-g12-two-cap-affine-fit-kernel-20261206.json) · [G40真实T4](../pursuits/mub6/notes/seed3-weighted-g40-true-t4-kernel-20261206.json) · [G40真实 residual](../pursuits/mub6/notes/seed3-weighted-g40-true-residual-kernel-20261206.json) · [原双侧源](../pursuits/mub6/notes/seed3-pure-g12-side-sign-source-20261206.json) · [原cap转移源](../pursuits/mub6/notes/seed3-g12-two-original-cap-transfer-source-20261206.json) · [原接口实际验证](../pursuits/mub6/notes/mub6-import-only-hadamard-basic-interface-kernel-20261206.json)。

### 15:40 原对象 proof term 重验、原 G12 cap1 strict

- 原同一 G12 AnchoredFamily 的 cap1 残差与严格范数实际通过，并含 exact Kref/coeffError 和四具名标准三公理审计。实际 cap31 Geometry/Gram 亦过核，仍走 cap31 Rim/Residual/Strict、联合存在、双侧与原 SeedTargetEHolds 的顺序，不将单帽严格范数等同于转移。
- 原 G12OriginalTubeBridge 旧链实际2400.70秒退出124。原两个依赖裁剪模块实际33个声明独立公理审计12.56秒；原 Basic raw `ConstantInfo` 11个在精细 import 的同锁上游中通过 `Kernel.Environment.replay` 并逐项全相等，23.79秒，实际偷读 umbrella 数为0。初次 raw 验证发现隐藏 `CStarAlgebra.toStarModule` 原依赖，补精确 `Mathlib.Analysis.CStarAlgebra.Classes`，之后先扫描全部 used constants 再送 kernel。不要以 `.ilean` 引用或声明 type 相等代替 proof 验证。Raw replay 诊断对象没有自动发布原声明；下一候选用普通 `Lean.addDecl` 同步 kernel，逐值相等和标准三公理审计，独立普通 import 消费者实际读取新对象后才考虑下游扩展；当前仅 Basic 的 theorem/defn kind，其他 kinds 需单独设计，不宣称原环境属性/实例扩展等价。
- 当前资源池4 CPU/24576MiB 四条原 proof 线：G40 TrueA2/D/T0（8GiB）、Seed3原首24行（4GiB）、G12 双原帽（4GiB）、97真实 Fourier LocalMethod联合（8GiB）。Seed3 原行0–12、743已完成对应 binding；独立 [24,48)、Seed2 [168,192)、raw 发布复验下个空位后准入。最新 FlexGate 实际 paced+balanced 15:38 去重5槽；新 GLM-5.3-flash/zhouqi 原 proof replay API 独立核查，不影响 Lean pool。

[cap1实际](../pursuits/mub6/notes/seed3-pure-g12-cap1-anchored-strict-kernel-20261206.json) · [原 Basic proof 重验实际](../pursuits/mub6/notes/mub6-import-only-basic-raw-kernel-replay-20261206.json)。

### 15:46 全域物理转移可分领清单（source-only）

运行 `python3 -B pursuits/mub6/experiments/export_selected_atlas_physical_inventory.py .replay/flexgate-development-20261205/selected-atlas-physical-inventory-candidate`，加 `--verify` 全量逐字节比较。锁定原 atlas、实际 kernel index 332模块中的原 Core 和328个分片源摘要；从其真实 `CapTag` 重新读2757原 seed+edge 全117132原索引。`ownerNNNN.json.gz` 采用原 owner（2775 为 edge）和原 slot；`used_groups` 保留原 group 序号/操作/完整排列/wind/几何与原含 boxes 的 SHA；`caps` 保留原整条 cap、原精确正分母及 T3 独立 alignment。不要以 ledger 代替球面覆盖、C1、LocalMethod 或 physical transfer。

| 分领线（seed 除注明 edge） | 原 slots | 完成门槛 |
| --- | ---: | --- |
| T0 polynomial | 13,519 | 每原 cap 的同原 winding、ChartMatches 与真实严格 interior |
| T1 非加权 polynomial | 22,545 | 9,597 leading 用 `LeadingT1.cap_transfer`；12,948 非leading 独立真实语义 |
| T1 weighted polynomial | 56,915 | 真物理图的 weighted 算子/remainder 与原双侧，按原 group 复用 |
| T1 weighted local_sphere | 4,381 | 原 cap 独立 plane/Gram/strict interior |
| T3 weighted local_sphere | 161 | 原独立 cap alignment、横向距离与物理 edge chart |
| Edge weighted local_sphere | 19,611 | 原 `EdgeTargetHolds` 和真实 edge 物理覆盖 |

slot 总数117132、实际使用 group93364。只给本批分领者一个完成门槛内相互不重叠的 owner/group/slot 区间；真实原 group proof 可跨同 group caps 复用，最终每一项都必须按原 cap 严格度和 side 条件单独登记。当前 G12 双帽→同图侧 signs 19模块的全部 setup 与实际检查 runner 已准备，不能以两条独立存在图拼接；2份全域 FlexGate review 及 raw replay 独立复核均实际退出0，其建议不是新 kernel 对象。当前实际 G12 cap31 几何到 residual 全过核，原 cap31 的同锚 strict 正在跑；G40 A2 前两原 row 实际通过；Seed3 原 0–13 与末743绑定实际完成。 [源级全域清单](../pursuits/mub6/notes/selected-atlas-original-physical-inventory-source-20261206.json)。

15:48 `Cap31AnchoredStrict` 实核125.22s，仅标准三公理；cap1 和 cap31 两个实际 strict 定理均接受显式同一 AnchoredFamily，因此不必另取一个独立 graph。联合原 cap binding/closure/audit 继续；其后 side runner 19节点正式过核和末端 `SeedTargetEHolds` 仍分层推进。[cap31实际](../pursuits/mub6/notes/seed3-pure-g12-cap31-anchored-strict-kernel-20261206.json)。

### 15:52 G12 联合实核和 C1 范围纠正

- 14个私有节点实际通过、11个具名公理审计只含标准三公理，`MUB6Joint.Seed3Pure.G12.Anchored.exists_original_tight_family_both_strict` 为同一真实 `AnchoredFamily` 两个原 cap plane 上的 strict 联合存在，不再拼接两个图；真实代表/side signs 的19模块 runner 已实际运行，`Bounds` exit0，Data 原 record frame.den 定义展开错误仅补 `rfl` 后续跑。单 cap 或两 cap strict 不等于安装物理 `SeedTargetEHolds`。[两帽联合实际](../pursuits/mub6/notes/seed3-pure-g12-two-original-anchored-caps-kernel-20261206.json)。
- 上游 `k` 是初始每轴网格细分；两 C1 exporter 保持所有原数据和实际物理条件，接收真实原 `k=3`。原 retained 252/2505 分布、Seed3 前后10源及两清单逐字节回归，实际原 Record2346 的224-bit 中心及数值候选独立核对；其 direct 标量失败真实阻止装配。[k 源审计](../pursuits/mub6/notes/c1-atlas-grid-subdivisions-source-audit-20261206.json)。
- 原 T1 非加权 polynomial 的22,545槽**不能全当 leading**：精确原模式为9,597 leading + 12,948 非leading，leading 中4,747 zero wind/4,850 nonzero wind。Seed6 和8的所有原 T0/真正 leading T1 已进行同原图精确有理预检，另有21个真实非leading槽不在此候选内。

15:55 Seed6/8 37个原 affine cap 的全部候选（19T0、18确切 leading，另21非leading）精确算术核对并重生22文件逐字相等。私有6节点在原已验 rounded T0 的纯2458-role setup 中先重建同名原 `RoundedLeadingT1` 源，不读旧 umbrella；其原 weigthed/NamesCap 定义需实际 exact interface 比较。四 shard+74具名独立 audit 仅源候选，按4GiB单 writer 运行 `seed6-seed8-linear-cap-candidates/run_checked.py run Audit`。FlexGate 最新15:53 paced/balanced 6个空闲去重槽，MiniMax-M4/ywj 实际审阅该批；原379节点的静态 narrow map 已全部原角色核对，下一步提取真实 `ConstantInfo` used constants（含 private），不能将235份 `.ilean` 对其余144原对象推断为完成证据。 [37源候选](../pursuits/mub6/notes/seed6-seed8-all-original-linear-caps-source-20261206.json)。
