# 在同一个 Lean 环境中连接两份最大数证明

`MUB6Joint.same_four_bases` 逐字连接上游的任意四个酉矩阵与 OQ 相同的矩阵模型。`MUB6Joint.greatest_three_of_atlas` 把上游四基排除交给 OQ 的最大元定理。它还需要一个 `EdgeAtlasCertificate` 参数，其构造进度见[全域证书重构](../../proof-plan.md#kernel-atlas)。该项目是显式调用的联合核验入口，上游原版使用另一 Lean 版本，只有移植工程与 OQ 都在同一 4.35 锁下构建后才能导入两侧模块。[上游端](../../sources/no-four-mubs/OQ/Global.lean) · [OQ 端](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasMaximum.lean)

从 OQ 仓根解包到配置的相对路径，再把联合核验工程放到仓根的构建缓存。解包只需执行一次，生成程序拒绝覆盖已有目录。两个路径依赖分别指向本检出和其 `.lake/mub6-upstream`；共同使用 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```bash
python3 -B pursuits/mub6/sources/no-four-mubs/materialize.py --joint .lake/mub6-upstream
joint=.lake/mub6-joint/work/package
mkdir -p "$joint"
cp pursuits/mub6/formalization/joint/{lakefile.toml,lake-manifest.json,lean-toolchain,MUB6Joint.lean} "$joint"/
mkdir -p "$joint/MUB6Joint"
cp -R pursuits/mub6/formalization/joint/MUB6Joint/. "$joint/MUB6Joint/"
python3 -B pursuits/mub6/experiments/export_stagec_terminal.py --graph "$joint/MUB6Joint/Seed0TerminalCatalog.lean"
cd "$joint"
qatlib-env --project . run -- lake build MUB6Joint.FirstSeed MUB6Joint.FirstBall
qatlib-env --project . run -- lake build MUB6Joint.Seed0Levels MUB6Joint.LeafGeometry MUB6Joint.FirstTerminal MUB6Joint.FirstLeafCases MUB6Joint.RefinedTerminal
qatlib-env --project . run -- lake build MUB6Joint
```

联合锁中的 12 个 Git 包已与两份源锁逐一核对。锁定 Lean 4.35 的具名构建 `MUB6Joint.FirstSeed` 已通过。它实际生成原版 `NoFourMUBs.SeedAtlas.Cert` 及首球适配的编译对象，`first_hC1` 公理闭包通过白名单检查。整体最大数的两个定理仍以全域证书为参数。[当前研究 PR](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)

## 分片重放 SC175

在新目录解包时可使用 `materialize.py --joint --split-sc175 <目录>`。程序核对固定发布的十二个原文件，把每个提示定义与其 `by decide +kernel` 证明放入一个可单独构建的模块，再由原模块导入。十二个原文件的声明均可逐字拼回。联合工程中可单验 `KernelAtlas.X.SC175.Subslabs.Cell00_00`，全量入口仍是 `NoFourMUBs.X.Radius0175`。第一个子格已通过具名 Lean 4.35 构建。完整 SC175 排除还需要其余子格、图证书及最终消费者的回执。

## 重放已发布 SC175 物理删边

[升序删边源码归档](../sc175-ordered-edges-source.tar.gz)包含实际核验的 17 个分块以及它们所用的数值定义。归档内的 `MANIFEST.json` 记录源码摘要和上游发布位表。解包到现有的隔离工作目录后，在归档内的 `sc175-pure-edge-arithmetic` 执行定向构建。

```bash
qatlib-env --project . run -- lake build KernelAtlas.X.SC175.UpperPairs.Rows.All
```

`edges_checked` 量化全部 408 个原标签的升序对，包括相同标签，合计 83,436 对。[完整声明、公理和实际分块对象](../../notes/sc175-ordered-edges-complete.json)

## 混合图谱的局部排除与全局接口

`phase_close` 处理发布包络中的任意相位矩阵。它把中心、切向和法向的范数界合成一个 `7/40` 界，并同时给出 Fourier 代表的行列置换与整数绕数。两重有限求和分别沿其行、列双射换元。[包络几何证明](MUB6Joint/FourierEnclosureGeometry.lean)

种子证书保留原参数图与 C1 字段。每个种子的局部排除可以采用 Stage C 树，也可用 Fourier 邻域排除与包含证明。`noFourMatrixBases_of_recordFreeAtlas` 将这两类种子接入同一个覆盖证明。边球使用原版 `NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert`。该定理仍需要实际种子和边球、种子及边球的边界转移、Fourier 锚点和 Tao 排除。`greatest_of_covers` 已通过 Lean 4.35 内核和公理审计，其结论是任意完整复正交基族的可达个数集合以 3 为最大元。声明仍显式量化这六项输入。[完整基的有条件最大元](MUB6Joint/Mixed/Greatest.lean)

各参数、结论及公理审计见[局部证书](MUB6Joint/Mixed/Core.lean)与[任意四基的消费者](MUB6Joint/Mixed/RecordFree.lean)。

## 单独核验原始首球的 C1 字段

[首球适配](MUB6Joint/FirstSeed.lean)把两侧复根等式、原坐标框架与 Frobenius 范数送入 NoFourMUBs 的参数类型。[字段提取程序](../../sources/no-four-mubs/first_hc1_projection.py)读取固定发布归档中 `SeedBallCert.hC1` 的字段原文、它用到的上游定义及 Frobenius 范数公式，再把同一份首球适配及字段类型交给 Lean。Hadamard 基本矩阵定义来自固定依赖的 `Hadamard6/Basic.lean`，提取时校验源文件 SHA-256。该检查可在 OQ 根工程单独运行，适用于还没完成上游整个模块树重建的工作区。

从准备过依赖的 OQ 根目录运行以下命令。数值检查覆盖首球 C1 的 202 个有理数、Stage C 用到的 36 个舍入中心项、两个切向范数和四个半径。单独字段检查核验原 C1 上的无前提见证。

```bash
joint=.lake/mub6-joint/work/package
first=./pursuits/mub6/formalization/joint/MUB6Joint/FirstSeed.lean
qatlib-env run -- lake build QatlibOpenQuestionsTests.MUB6ReleasedMatchedRoots QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRoundedCenter
python3 -B pursuits/mub6/experiments/export_first_hc1_input_check.py .lake/ReleasedFirstSeedInputs.lean
qatlib-env run --no-prepare -- lake --no-build lean .lake/ReleasedFirstSeedInputs.lean
python3 -B pursuits/mub6/sources/no-four-mubs/first_hc1_projection.py \
  "$joint/.lake/packages/hadamard6_formal/Hadamard6/Basic.lean" "$first" .lake/FirstSeedC1.lean
qatlib-env run --no-prepare -- lake --no-build lean .lake/FirstSeedC1.lean
```

发布的第 0 条记录取正方向。其 C1 字段只描述原椭球内每一点的匹配及相位误差。首球 Stage C 排除、其余种子的各自字段与全域拼接进度见[证明记录](../../proof-plan.md)。


## 从原始 Stage C 输入构造首球

[首球记录](MUB6Joint/FirstBall.lean)的 `from_released` 接受一个 `StageCCert`，其中中心取原程序按 binary64 算出的 `Pc`。它填入发布的首球数据、框架可逆性、列范数与 Frobenius 范数界及 C1。位移从 `δ` 变为 `δ + (P/(2π) − Pc)`，使物理矩阵中的总相位保持相等。[舍入证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstRoundedCenter.lean)逐项夹住 36 个相位，给出换心的 Frobenius 误差至多 $8.95\times10^{-17}$。[半径证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstRecordFrame.lean)在法向、列及全矩阵的已发布半径中留出了同一份余量。实际 `StageCCert` 仍需要每片连续叶子和每条所用删边的证书。

<a id="seed-hints"></a>
## 用整数见证重放首球的叶树

从 OQ 仓根执行以下命令。上游检出固定到 `827b48379bf52fc0272654afe54f682f7eb77036`，Python 环境需有上游实现的 NumPy 和 python-flint 依赖。生成步骤保存 144 个分片及中心、切向和算子范数的 Lean 数据模块。重放步骤逐格读取既有方向和标签，在每一个细分节点检查全部 32 个子格。两个命令报告相同的见证摘要。可用 `--slab 0 0` 单独复核一个分片。

```bash
upstream=/path/to/NoFourMUBS
hints=.lake/mub6-seed0-hints
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/check_seed0_hinted_cover.py "$upstream" --output "$hints"
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/check_seed0_hinted_cover.py "$upstream" --verify "$hints"
```

首球 192 个角度的相位表、36 个中心相位及五个坐标的四级二叉树可在同一 Lean 工程独立核验。`Data.lean` 每四个相位条目作一次内核归约，再合成原版 `tabOK`。用上述 `--output` 生成数据后，在 OQ 仓根执行以下命令。

```bash
joint=.lake/mub6-joint/work/package
cp "$hints/Data.lean" "$joint/MUB6Joint/HintSeedData.lean"
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.HintSeedData MUB6Joint.HintNorm MUB6Joint.FirstHintedSlab MUB6Joint.HintBinding)
```

附加 4,664 个终端地址各自对应的真实图标签已收录在 OQ 库。下列命令可核对生成源码与仓内模块逐字相同，并重新构建标签半径定理。

```bash
python3 -B pursuits/mub6/experiments/export_seed0_hinted_labels.py "$hints" "$hints/Seed0HintedLabels.lean"
cmp "$hints/Seed0HintedLabels.lean" QatlibOpenQuestions/OpenQuestions/MUB6/Seed0HintedLabels.lean
qatlib-env run -- lake build QatlibOpenQuestions.OpenQuestions.MUB6.Seed0HintedLabels
```

将已核实的方向和标签索引放入源递归实际消费的同一串提示后，可分别重放 144 个分片。低两位沿用源方向标志；标签索引 0 至 740 指向原图，741 至 754 指向 14 个需细分的父格。导出程序检查每个实际到达的地址、方向、叶归属及分片末端。

```bash
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/export_seed0_native_hints.py "$upstream" "$hints" .lake/mub6-seed0-native
```

整数见证还可生成 144 个具名 Lean 分片和一个按源序取齐全部分片的消费者。联合定理 `HintCover.closed` 已由内核验证：若这 144 条有限检查成立，任意首球相位都落在一个完全排除或带有原图标签的闭格中。对于 14 个需细分的父格，定理先取覆盖该点的子格，再给出标签。单独重放一个分片和构建整个叶树可分别执行。

```bash
OPENBLAS_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/export_seed0_native_hints.py "$upstream" "$hints" "$joint/MUB6Joint/Seed0Native" --lean
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.HintCover MUB6Joint.Seed0Native.Slab10_05 MUB6Joint.FirstMixedSlab MUB6Joint.HintedBall MUB6Joint.FirstBallChecks)
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.Seed0Native.Whole)
```

对单次归约触及内核预算的稠密格，可给上面的导出命令加入 `--split-after 257`。它为消费至少 257 个提示词的原三层子格生成 32 个子证明，并保留原端点。两个配置生成的 144 条整数提示流逐字节相同。已通过的分片可以沿用其受测源码，整树仍以 `Seed0Native.Whole` 的构建结果为准。

### 全种子中心算子范数

以下命令分别复算 2,775 个种子的整数比较，以及为其中残差最大的 410 号生成具名内核目标。运行目录及 `joint` 沿用上文配置。数值复核覆盖了全部输入。410 号具名目标已经在锁定 Lean 4.35 中通过公理审计。

```bash
python3 -B pursuits/mub6/experiments/check_atlas_center_norms.py
python3 -B pursuits/mub6/experiments/check_atlas_center_norms.py --seed 410 --lean "$joint/MUB6Joint/CenterNorm"
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.CenterNorm.Seed0410)
```

全量目标把每 25 个原序种子写在同一模块内，共 111 组。每组逐个证明真实中心的 `e0OK`；`Whole.bound` 按种子编号取出证书。这减少了重复装载联合工程依赖的次数。全量 Lean 回执仍待取得。

```bash
python3 -B pursuits/mub6/experiments/check_atlas_center_norms.py --lean "$joint/MUB6Joint/CenterNorm"
(cd "$joint" && qatlib-env --project . run -- lake build MUB6Joint.CenterNorm.Whole)
```
