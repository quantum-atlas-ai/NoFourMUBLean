# 可复用 Fourier 排除定理的 97 个种子包络

对固定发布的 2,775 个种子，取相位矩阵集合
$$
  Q=P+Uw+e,\qquad \|w\|_2\le r,\quad \|e\|_F\le n.
$$
允许行列置换、行列重新定相和逐项整数绕数。用精确有理数检查，**恰有 97 个**种子的这个完整集合包含于 Fourier 中心的半径 $7/40$ 闭邻域。以下计数针对发布的 $P,U,r,n$。其应用于实际匹配 Hadamard 代表需要相应种子的 C1 证明。SC175 已给出在该邻域中的 Hadamard 矩阵无法成为四基的一条边。[上游相位形式定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/X/Radius0175.lean)

## 包含见证

令 $h$ 表示同时去除行均值和列均值的正交投影。为每个入选种子给出两个排列 $a,b$、整数矩阵 $W$，并令 $k_{ij}=(a_i b_j\bmod6)+6W_{ij}$。若 $\lambda$ 是 $U$ 的算子范数上界，充分条件为
$$
  \|h(P-\pi k/3)\|_F+\lambda r+n\le 7/40.
$$
这里 $\pi k/3$ 是重排的 Fourier 相位再加 $2\pi W$。在原检查器的 $Q-P_F+2\pi N$ 约定下，逆置换须同时作用于矩阵和绕数，中心修正使用 $-W$。任意允许扰动的附加范数由 $\|h(Uw+e)\|_F\le\lambda r+n$ 控制。

对 $B=7/40-\lambda r-n$，分别在 $\pi$ 的两个二十位有理端点检验 $B>0$ 和 $\|h(P-\pi k/3)\|_F^2\le B^2$。该平方范数是关于 $\pi$ 的凸二次式。验证器另外检查 $\lambda^2 I-U^\top U$ 的正定证书。97 行的整数置换、绕数、预算及两个精确平方值均可从发布文件重算，未压缩见证的 SHA-256 为 `75655073e5d32002e04da1d793dccc5d638cb9354411a0aa34762d654feebb01`。全部 97 行相对于半径的保守余量均严格大于 $452401543/10^{12}$ 弧度。[见证](../notes/fourier-seed-enclosures.json.gz) · [生成与检查](../experiments/check_fourier_seed_reuse.py)

## 前四个种子的 Lean 中心界

种子 2346、2569、2598、2634 保留发布数据中的相位、切向框架、半径、行列置换和整数绕数。四条具名检查逐条用 Lean 内核验证 Gram 不等式及 π 两个有理端点上的中心预算。对固定的种子和位置，双重去均值后的相位差是 π 的仿射函数。其平方范数的凸性把两个端点的不等式延伸到真实的 π。

`Group00.centers` 对四行中的任意一行给出投影中心的平方范数界，调用它只需一个 `Fin 4` 下标。该定理及每一行的检查都在构建时审计公理。要把这个界用于实际匹配的 Hadamard 矩阵，还须证明其代表满足发布的相位包络，并在置换及绕数变换后调用 SC175。[实数中心界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedReuse.lean) · [四行数据及内核消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Group00.lean)

联合定理 `group00_near` 已在 Lean 4.35 通过公理审计。对以上四个种子中的任意一个，给定满足发布半径与法向误差界的 $w,Q,N$，它构造等价相位代表 $Z$ 与整数绕数 $M$，并证明 $\lVert h(Z-P_F+2\pi M)\rVert_F\le7/40$。该定理直接使用四条具体有理数检查。局部四基排除还需在相同工具链完成 SC175 的有限算术重放。匹配 Hadamard 代表进入该包络仍取决于原 C1。[四球包络定理](../formalization/joint/MUB6Joint/Mixed/FourierGroup00Bounds.lean) · [范数与坐标接合](../formalization/joint/MUB6Joint/Mixed/FourierChecked.lean)

## 全部种子的独立核验

独立实现直接读取固定上游 Git 提交的证书。用 225 个行列矩形的二阶差分平方和除以 36，重算每个端点的投影范数平方，逐项重现全部 194 个值。四阶 Gram 矩阵的 388 个顺序主子式均为正。对外点使用相同的精确矩形算术，无需浮点优化器。[核验程序](../audit/fourier_seed_enclosures.py)

| 种子数 | 核验所得结论 |
| ---: | --- |
| 2,374 | 中心的某个锚定矩形与所有六次单位根的对应角距离都超过 $2(7/40)$。 |
| 88 | 锚定矩形的必要六次根余数无法分解成行列排列的乘积。 |
| 184 | 中心有相容排列，但其水平投影的范数已超过 $7/40$。 |
| 32 | 中心可达邻域，包络内有显式的切向和余项扰动落在所有等价 Fourier 闭球之外。 |
| 97 | 整个包络通过包含见证。 |

当水平距离不超过 $7/40$ 时，每个锚定矩形的残差至多 $7/20<\pi/6$，因而至多有一个候选的 $\pi/3$ 整数倍。对其余 32 个种子的外点，还验证了残差仍严格小于 $\pi/6$，任何成功重排都必须使用同一组锚定整数，投影范数因而唯一。外点属于允许的仿射误差集合，未要求它们本身为 Hadamard 矩阵。实际满足原匹配方程的集合可能更小。[外点的 32 个整数方向](../notes/fourier-envelope-outside-directions.json)

## 接回全局证明

联合构造 `checked_seed` 已通过 Lean 内核及公理审计。它从同一个有理数见证的 Gram 检查推出任意实切向的六个列范数界和全矩阵 Frobenius 界，将这些界与局部 Fourier 排除一起装入覆盖定理实际消费的 `Mixed.SeedBallCert`。调用还需原参数图的可逆性、整球匹配代表的 C1，以及共用的 `XExclusion (7/40)`。[已核的构造](../formalization/joint/MUB6Joint/Mixed/FourierChart.lean)

97 个种子可以把 SC175 用作局部的四基排除。现有 `SeedBallCert` 的字段直接要求 `StageCCert`，后者还要对允许扰动提供树和图。要真正省去这 97 次局部 Stage C 计算，覆盖消费者必须接收由 SC175 推出的局部排除，并保留其他种子的原树证书。还需要建立这些真实种子的 C1 与边界转移。当前整表包含与外点分类由精确算术程序完成，其 Lean 实例与原版消费者正在接合。[原种子证书](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean)

在 OQ 根目录下复验，`$upstream` 指向含固定发布提交的 NoFourMUBS 检出。

```bash
python3 -B pursuits/mub6/experiments/check_fourier_seed_reuse.py pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz
python3 -I -B -O pursuits/mub6/audit/fourier_seed_enclosures.py "$upstream" pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz pursuits/mub6/notes/fourier-seed-enclosures.json.gz pursuits/mub6/notes/fourier-envelope-outside-directions.json
```

### SC175 原始提示词的分段解码

`Cell00_03` 的发布声明将 12,432 个词按基数 $2^{62}$ 打包为一个整数。`Replay00_03.original` 已在 Lean 4.35 证明，按原树的后缀拼出的列表与发布声明 `hs_0_3` 相等，传递公理只有 `propext`。715 个块分为 23 个模块。每块核验低位数字、长度和进位，每个模块把高位接到上一个模块已经核准的整数。读回模块源码 SHA-256 为 `770df259dbdb12d1f9c2055d21934c1724bb6baf0d8a0bb99eb21e6770c8db16`，编译对象为 `147a05d7091bd42e45a3a79faf8cdf52dfce6aa5bd7cd6198358ae37d31d5dcf`。物理分片也已通过。12 份子树证明按原遍历顺序合成 `sub2_0_3`，核验的是原始打包声明上的 `subL = true`，公理仅为 `propext`。把下文物理生成命令的参数换成 `--cell 0 3 --explicit-command-import` 可重建该目标。[40 份源码摘要及内核回执](../notes/sc175-cell00-03.json)

从固定上游检出运行下列命令，可以重建已验的 26 份 Lean 输入。将输出的 `KernelAtlas` 放到分片工程的 `kernel_atlas/lean` 中，即可定向构建 `KernelAtlas.X.SC175.HintData.Cell00_03`。[解码引理](../sources/no-four-mubs/sc175/PackedSteps.lean) · [从原版遍历重建分块](../experiments/export_sc175_hint_parts.py)

```sh
python3 -B pursuits/mub6/experiments/export_sc175_hint_parts.py "$upstream" "$output" --cell 0 3
```

### SC175 发布图的六轮五着色覆盖

从固定 `Rows2.lean` 的 407 个分支读出 408 行，正交图保留 44,124 个有向邻接位，互无偏图保留 109,600 个。按标签依次构造五色覆盖，每轮只保留上一轮未删去的标签。各轮开始时的大小为 408、182、131、98、57、35，第六轮后为空。合并可复用的色类得到 864 个独立集。

Lean 已逐项核准所有独立集、互无偏图的对称性、各轮的标签和每条覆盖。169 个有限检查模块及其汇总均已编译。汇总定理 `ColorCertificate.source_cover` 使用 `propext`、`Quot.sound`，源码 SHA-256 为 `7e6c25d6c02b00880d165d62650f7106be1d59d370fdcde806fd4ff41e464caf`，编译对象为 `715a9d8897dbd6b8b8e7e33ffd6b097dc30048d70972f2953aac9140b81c8154`。生成器从上游提交 `827b48379b` 的图文件可逐字重建这批已验的 172 份 Lean 输入。[发布图着色生成器](../experiments/export_sc175_color_cover.py) · [有限结论](../sources/no-four-mubs/sc175/color/Whole.lean)

`ColorCertificate.no_two_six` 已用原版的 `oR2`、`uR2` 行函数证明不存在两个交叉相容的六团。Lean 逐行比对 408 个标签，证明六个基向量的五种颜色必有重复，再按删除轮次排除两团。本项结论没有证书参数，公理为 `propext`、`Classical.choice` 和 `Quot.sound`。源码 SHA-256 是 `9e4690e8048e41c8f4051a7ed13c4ea3d4f0247a15d0bbdfbb3fd5000a919bc2`，对象是 `4f3bbb0a6d8add916c75f24f3b1b1826c9fc9cb8ef5a65bbb29e07b5205069f8`。独立工程保留上游全部 818 条行函数声明的字节，并以 Lean 核准的等式将其接入着色证书。SC175 的物理删边不等式和连续树分片仍须另验。[行函数比对](../sources/no-four-mubs/sc175/color/SourceRows.lean) · [六团排除](../sources/no-four-mubs/sc175/color/Six.lean)

从固定上游重建下列独立目标可复核六团排除。省略 `--standalone` 时生成同一组着色证书模块，可放入已有完整上游工程并使用其原 `Rows2` 模块。

```sh
python3 -B pursuits/mub6/experiments/export_sc175_color_cover.py "$upstream" "$output" --standalone
cd "$output"
qatlib-env run --allow-local-heavy --jobs 1 --lean-threads 1 --memory-budget 2GiB -- lake build KernelAtlas.X.SC175.ColorCertificate.Six
```

### 密集物理分片的有界内核归约

`Cell00_04` 的原始物理谓词 `sub2_0_4` 已在 Lean 4.35 的独立整数检查工程通过，传递公理为 `propext`。生成器从发布的九个文件逐条提取 975 个定义，保留声明名和定义体，采用 `Fin 3 ⊕ Fin 3` 对应的原坐标类型。每个子树证明先检查实际消费的提示词，再将未消费后缀传入下一棵子树。该格共 5,107 个提示词，六份物理子证明与原始打包等式合成同一条 `subL` 检查。完整几何工程对这些算术定义的调用另行构建。

物理生成器使用固定上游的 Python 依赖，这次复算使用 NumPy 2.2.6、python-flint 0.9.0。从固定提交生成的 24 份 Lean 源码均与核验工程逐字相同。`Cell00_04.lean` 的源码 SHA-256 为 `0bbb2e8cc9bf7a468a2504d416ba9526206a93b35c4550c691cb488dd125f732`，对象为 `c6a9dbc8c2b88607e3414c2a76c4141508e6208f6f5c2439c1b4fa96c6151281`。[物理分片生成器](../experiments/export_sc175_physical_cell.py) · [原算术声明的提取](../experiments/project_sc175_arithmetic.py)

```sh
python3 -B pursuits/mub6/experiments/export_sc175_physical_cell.py "$upstream" "$output" --cell 0 4
cd "$output"
qatlib-env run --allow-local-heavy --jobs 1 --lean-threads 1 --memory-budget 4GiB -- lake build KernelAtlas.X.SC175.Subslabs.Cell00_04
```

原始短分片回执现有 23 片。每个已收录的具名 `sub2` 定理均在固定的 `subL` 物理检查器上使用发布的整片 `decide +kernel` 通过，公理均为 `propext`。使用上述生成器的 `--direct` 和相应的 `--cell A B` 参数可逐字节重建其输入。[逐片声明、词数、检查点和源码及对象哈希](../notes/sc175-short-physical-cells.json)

分段归约的具名回执现有 45 片。每片核验原发布 `subL` 物理谓词，传递公理均为 `propext`。表中记录的源码集合按路径排序，将路径与文件 SHA-256 组成紧凑 JSON 对象后计算 SHA-256。Lake 另行重算根模块的源码与对象指纹。[逐片词数、生成选项和编译摘要](../notes/sc175-segmented-physical-cells.json)

另有五片从实际编译对象核对了原始打包声明、完整 `subL` 类型与直接导入，合计 47,237 个原提示词。连同后来核对的 (8,10) 和 (9,1)，按发布坐标去重已有 77/144 个窗口通过提示检查。连续覆盖仍按已验的 33 个窗口记录。[编译对象与逐片回执](../HANDOVER.md#12-月-4-日的升锁接续)

物理标签交换时，相位和变为原和的复共轭。正交所需的零值和互无偏所需的模平方因此保持。Lean 的 `OrderedPairs.directions` 把每个升序对的物理排除接到两个有向图字段。保留边在两个方向上都要通过位图检查。算上对角线，这样只需重放 83,436 对。[交换对称性与两个方向的构造](../sources/no-four-mubs/sc175/PairSymmetry.lean) · [内核对象与公理](../notes/sc175-physical-edge-symmetry.json)
