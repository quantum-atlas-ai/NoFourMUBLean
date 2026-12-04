# 四相位 atlas 的球面覆盖

Cárdenes Wuttig–Tindall 的 `EdgeAtlasCertificate` 在每个图的边界上需要两类证据。第一类证明整个边界被列出的区域覆盖（`hcover`），第二类证明各区域中的点确实转入目标图的内部（`htransfer`）。上游在零基编号的 2,775 个 seed 球和 1 个 Fourier 边界球上合计使用 117,391 个球冠。归档保留了完整证书的原始字节；压缩包的 SHA-256 为 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。顶层 `records=[]` 表示没有常规 full-matrix records；Tao 的零维记录以顶层 `tao` 字段单独给出，由上游检查器构造。[原始覆盖与转移字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) · [证书格式](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/FORMAT.md) · [完整证书](../sources/no-four-mubs/seed_atlas_certificate.json.gz) · [原始许可](../sources/no-four-mubs/seed-atlas-LICENSE)

## 四个原始 seed 的 Lean 证明

将球冠的整数法向量记为 $v$，精确 dyadic 高度记为 $h>0$。半径 $r>0$ 的球面上，冠的条件为 $hr\le v\cdot w$。如果点避开给定 seed 的全部冠，则它满足一组严格线性不等式。因此可以先用有理线性组合推导 $-b_i r\le w_i\le b_i r$。下表列出的证书均满足 $\sum b_i^2<1$，与 $\sum w_i^2=r^2$ 矛盾。这条证明只使用原始法向量和高度，不依赖上游输出的凸包面表。

| Seed | 冠数 | $100(b_0,b_1,b_2,b_3)$ | Lean 定理 |
| --- | ---: | --- | --- |
| 2747 | 6 | $(34,18,12,42)$ | `seed2747_covers` |
| 2762 | 5 | $(25,54,36,18)$ | `seed2762_covers` |
| 2763 | 6 | $(44,29,48,52)$ | `seed2763_covers` |
| 2772 | 5 | $(46,20,54,16)$ | `seed2772_covers` |

这些定理在 `QatlibOpenQuestions.MUB6.SeedAtlas` 命名空间对所有实数半径和所有实四维方向量化。`CoversSphere.exists_cap` 将使用者给出的 $\sqrt{\sum w_i^2}=r$（上游 `wnorm` 的定义）转为一个包含该点的原始球冠。提取脚本逐行比对 Lean 数据、上游二进制有理高度的精确分数、法向量和冠次序。每个冠所引用的目标图编号及转移不等式仍须使用原始记录验证。[定理与实际数据](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapBounds.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasCapBoundsRegression.lean)

## 用超立方体的面检验密集球冠

对非零方向按绝对值最大的坐标归一化，得到 $[-1,1]^4$ 的八个面之一。把一个三维面分成八个 dyadic 子盒。若某个冠的锥 $\{y:h\|y\|_2\le v\cdot y\}$ 包含子盒的八个顶点，则由凸性也包含该盒。每个顶点具有整数齐次坐标 $a$，若 $h=p/q$，可用 $q(v\cdot a)\ge0$ 和 $q^2(v\cdot a)^2\ge p^2\sum a_i^2$ 精确检查。树的叶子记录冠编号，内部节点须有全部八个孩子。复核器根据另一套有理中点坐标重建全部叶顶点。Lean 中 `cap_on_box_of_vertices` 证明了从顶点到盒内所有实点的蕴含。树的读取、分割和逐顶点数字运算目前在 Python 中完成。[盒上蕴含](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapCone.lean) · [生成与复核脚本](../experiments/cover_seed_atlas_spheres.py)

在首四个 seed 上分别获得 3,396、4,810、2,318、3,473 个叶节点的完整树，最大细分深度依次为 10、11、8、7。相同程序也覆盖上表四个 seed。以下命令从仓根重放八个指定实例，`--write` 只保存成功实例，选中实例有未决盒时程序返回非零。全量重放使用下节的分片入口。

```bash
python3 -B pursuits/mub6/experiments/check_seed_atlas_cap_rows.py
python3 -B pursuits/mub6/experiments/cover_seed_atlas_spheres.py --seed 0 1 2 3 2747 2762 2763 2772 --max-nodes 18000 --write /tmp/mub6-c2.json
python3 -B pursuits/mub6/experiments/cover_seed_atlas_spheres.py --verify /tmp/mub6-c2.json
```

## 2,776 个边界的精确分割树

在同一份固定原始证书上，生成并用独立的遍历模式回读了全部 2,775 个 seed 和 1 个边界球。文件包含 2,776 份按零基索引命名的完整树。总计 18,162,288 个节点，15,894,778 个叶，最深 21 层；其中 Fourier 边界占 1,348,040 叶。每个叶节点的 8 个顶点都用任意精度整数验算；搜索时使用的浮点筛选不参与回读。几何结论仅涉及每组球冠的全边界覆盖。树的全量数值回读在 C++ 中执行，以及上文 4 个具体 seed 的 Lean 全称证明，分别记录。[分割树及逐记录清单](../sources/no-four-mubs/phase-sphere-cover-trees.tar.gz) · [数值核验器](../experiments/phase_atlas_cap_tree.cpp) · [全量与分片入口](../experiments/batch_phase_atlas_spheres.py)

归档 SHA-256 为 `1eda24477f1a3c14a54421a9f71e8e4b542d3e3b7b36a94628674eae12e0c238`。每份树以八个面（轴编号 0 到 3，每轴先负后正）的次序先序编码节点。无符号 LEB128 的 0 表示八个按三位二进制字典序排列的子节点，非零值减一是冠编号。回读要求用尽文件。`manifest.json` 分别绑定原证书、提取的有序法向量和有理高度、实际树字节。

具备 C++17 编译器和 Boost.Multiprecision 头文件时，可从仓根执行：

```bash
g++ -std=c++17 -O2 pursuits/mub6/experiments/phase_atlas_cap_tree.cpp -o /tmp/mub6-cap-tree
mkdir -p /tmp/mub6-c2-replay
tar -xzf pursuits/mub6/sources/no-four-mubs/phase-sphere-cover-trees.tar.gz -C /tmp/mub6-c2-replay
python3 -B pursuits/mub6/experiments/batch_phase_atlas_spheres.py --binary /tmp/mub6-cap-tree --out /tmp/mub6-c2-replay --jobs 3
```

空输出目录将重新构造所有树。已有树会针对同一原始证书直接复核。指定 `--start I --stop J --skip-edge` 可拆分半开 seed 区间；省略 `--skip-edge` 同时复核 Fourier 边界。程序对缺孩子、越界的冠、顶点不属于冠、尾部额外数据或未完成分割返回失败。

## 把整数树接回实球面

`CapTree.check` 的叶对有理高度 $p/q$ 检查整数不等式 $q(v\cdot a)\ge0$、$q^2(v\cdot a)^2\ge p^2\sum a_i^2$。`CapTree.sound` 给出回到实域的数学保证：一个通过的树覆盖输入盒中所有正比例代表的方向。其证明把整数比较转到欧氏范数，再用顶点凸性和两个子盒的穷尽性。`coversSphere_of_faceTrees` 选取实向量绝对值最大的坐标并归一化到对应的有符号面，最后在实际半径上产生原始冠。全部中间蕴含都在 Lean 内证明。[反射检查器及可靠性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapTree.lean)

seed 1892 的原始 7 个冠与固定 272 节点树已用这条通路核验。`seed1892_tree_covers` 由 `by decide +kernel` 对整数测试求值，再调用八面定理；严格消费者给出对任意 $r>0$、$\sqrt{\sum_i w_i^2}=r$ 的真实球冠。目标 mathlib 版本下，对源码和严格消费者逐项联编，四个线性界定理与新树定理的公理集合均为 `propext`、`Classical.choice`、`Quot.sound`。[完整实例](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapPilot.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasCapPilotRegression.lean) · [按编号导出 Lean 实例](../experiments/export_phase_atlas_cap_tree.py)

对 seed 0（34 个冠、3,396 个叶），将树拆成每段至多 128 叶；每段内核约简整数判据，段与段之间用 `BoxCovered.of_same` 核对八个整数端点，再由 `boxCovered_split` 合并父盒。在 OQ 精确依赖下对同一源码、分片、拼接与公理查询联编，获得 `Generated.Seed0000.sphereCovered`，只使用三项标准公理。单核 supervisor 校准总墙时 217.62 秒，用户态 242.59 秒，峰值 RSS 为 1,836,064 KiB（含依赖核查与通用源码编译）。同一实例一次性约简整棵树在单次 4 GiB 预算下报告内核内存不足。分片的接口保持每个实球面方向的存在量词。[可按 seed 范围或 Fourier 边界球导出分片](../experiments/export_phase_atlas_lean_shards.py)

可在独立验证工作树以 `python3 -B pursuits/mub6/experiments/export_phase_atlas_lean_shards.py QatlibOpenQuestions/OpenQuestions/MUB6/PhaseAtlasBatch --start 0 --stop 1` 生成分片，输出的 `...Seed0000.Result` 是实际 Lake 目标。每个结果模块都查询最终全称定理的公理。完整 2,776 条树的 C++ 回读与已核内化的个别实例分别记账。

以 550,347 个极点替代盒树的降本方案及其实际核验范围，见[极点与相邻边证书](phase-atlas-polar-neighbors.md)。

完整 `EdgeAtlasCertificate` 还需要其余边界的核内证据、全部转移、各图的解析包络与 Stage C 排除、Fourier 图的图像及锚点、Tao 排除与最终组装。[上游末端定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXFinal.lean)

**衔接 C1 时的第一个数值输入。** 上游的 `certify_c1` 先尝试整球法，失败后才把图细分。公开 Arb 回执的 2,775 个 seed 全部记录 `c1_boxes=0`。整球法首先从水平相位中心 `P` 的去相位形式选出横、纵两个侧块，每块须在 6 个实相位变量上解一个方程组。上游 `certified_side` 数值精化中心，取 $\varepsilon=2^{-100}$，用近似逆 $Y$ 验证闭盒中的 $q=\sup\|I-YJ\|_\infty<1$ 以及 $\|YF(p)\|_\infty+q\varepsilon<\varepsilon$。Lean 重放这一路线需要从原相位重建或导出可核的中心、$Y$、指数函数和雅可比区间；现有源文件提供程序与原图参数，逐 seed 回执则保存摘要。OQ 的 `image_contains_zero` 以已知 $F(x)=0$ 为前提证明零点落在估计盒中；要恢复论文的中心侧块，还需构建闭盒内实际零点并认证分支，随后验证整球余项与朝向。[整球与 fallback 的选择](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/seedcert.py#L621-L638) · [六维中心证书](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py#L142-L162) · [上游回执](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/arb_receipt.json) · [现有零点包络引理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/MUB6RationalKrawczyk.lean)

2026-12-01 对 seed 0 重跑固定版本的 `centre_sides` 与 `wholeball_c1`。在两次 `certified_side` 正常返回时，只读捕获各自的六维中心 $p$、$6\times6$ 近逆 $Y$、$F(p)$ 的六个实区间、整盒 $J$ 的 36 个实区间及 $q,b$ 的保守上界。下列数值取自 224-bit Arb。压缩原件保留带符号尾数和二进制指数构成的精确 dyadic 数，两侧的相位次序及指数表均记录在内。[完整双侧见证](../notes/no-four-mubs-seed0-center-sides.json.gz) · [重放及精确算术复核脚本](../experiments/capture_atlas_center_sides.py)

| seed 0 的侧块 | $q$ 上界（十进制近似） | $b=\|YF(p)\|_\infty$ 上界（十进制近似） | $\varepsilon$ |
| --- | ---: | ---: | ---: |
| 横侧 | $8.726893\times10^{-30}$ | $8.286109\times10^{-67}$ | $2^{-100}$ |
| 纵侧（中间两个种子相位互换） | $9.509672\times10^{-30}$ | $7.323552\times10^{-67}$ | $2^{-100}$ |

独立用有理端点对每个矩阵项重做区间乘加，得到 $\|I-YJ\|_\infty\le q<1$ 和 $\|YF(p)\|_\infty\le b$，且 $b+q\varepsilon<\varepsilon$；这里以捕获的实区间为输入。整球重放还得到余项上界 `0.007185389799358612`，小于原图预算 `0.009646268240401103`。上游回执的上界 `0.0071853897993586135` 与本机末位略有差异，两次均在同一预算内。原始三角函数、整盒雅可比区间以及从双侧根到整球的推导仍待 Lean 内核核验。重放时使用 Python 3.12、numpy 2.2.6、python-flint 0.9.0；在此环境运行 `python3 -B pursuits/mub6/experiments/capture_atlas_center_sides.py /path/to/pinned/NoFourMUBS /tmp/seed0-c1.json.gz`。

### Seed 0 的双侧区间算术经 Lean 内核核验

每侧的公开数据给出四个 seed 相位、六维中心点、一个精确 dyadic 近逆矩阵 $Y$、中心处六个残差区间及管内 36 个 Jacobian 区间。Lean 对每个区间乘以 $Y$ 中相应的有符号系数，按正负排序端点并求和，对 $I-YJ$ 再逐行累加绝对值上界。两侧均经 `by decide +kernel` 逐项验证，得到 $0\leq b$、$0\leq q<1$、$0<\epsilon$、$b+q\epsilon<\epsilon$。通用实数定理同时推出 $\lVert YF\rVert_\infty\leq b$ 及 $I-YJ$ 的每个绝对行和均不超过 $q$。[区间算术及实数定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterIntervals.lean) · [种子 0 的原始两侧数据与内核证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterPilot.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasCentersRegression.lean)

实数结论的两个输入条件有明确数学内容。给定原侧方程 $F_\theta$ 与中心 $p$，需证明每个 $F_\theta(p)_i$ 位于给定的中心残差区间。给定任意 $\lVert x-p\rVert_\infty\leq\epsilon$，还需证明每个 $D F_\theta(x)_{ij}$ 位于给定的 Jacobian 管区间。这两组包含关系来自原始 Arb 三角函数运行，当前 Lean 消费者显式接收它们。独立算术证明及水平、竖直实例公理检查仅出现 `propext`、`Classical.choice`、`Quot.sound`。OQ 锁下监督执行源码与消费者联编耗时 50.97 秒，峰值 RSS 1,083,360 KiB。[精确重导出器](../experiments/export_atlas_center_intervals.py)

### Seed 0 的真实正弦、余弦与中心残差

两侧共用 27 个不同的有理相位线性组合。对每个相位 $x$，先在 $x/2^{128}$ 以 Mathlib 的正弦三次、余弦二次带余项界给出起始盒，然后用 550 位定点整数和双角公式作 128 次倍角。每一步都检查输入分量绝对值和舍入误差，以八步为一组检查端点，最终正弦、余弦的绝对误差均不超过 $2^{-241}$。两侧各六个真实残差由同一发布系数矩阵、相位点与三角函数相加。Lean 对每行验证系数绑定和两个区间端点，两个无假设结论 `horizontal_residual` 和 `vertical_residual` 直接给出真实 $F_\theta(p)$ 在原始 Arb 残差盒内。监督联编耗时 88.10 秒，峰值 RSS 1,389,760 KiB，公理查询仅见三项标准公理。[倍角证书可靠性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrigTrace.lean) · [27 个实际相位与证书](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterAngles.lean) · [两个真实残差](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterResidual.lean) · [从原始数据重导出](../experiments/export_atlas_center_trig.py)

### Seed 0 原始两侧闭盒内的唯一精确解

对闭盒内任意 $z$，整数相位行 $a$ 的变化满足 $|a\cdot z-a\cdot p|\leq\lVert a\rVert_1\epsilon$。由三角和角公式、$|\sin h|\leq |h|$ 与 $1-\cos h\leq h^2/2$，正弦的变化至多为 $|\cos x|r+r^2/2$，余弦的变化至多为 $|\sin x|r+r^2/2$。将已证的 27 个相位及这些界代入真实导数，Lean 验证水平、竖直两管的共 72 个源区间，包含所有结构零。结合实际残差及闭球压缩定理，`center_sides_have_unique_zero` 对任选一侧无条件给出唯一的 $z$，使 $\|z-p\|_\infty\leq 2^{-100}$ 且 $F_\theta(z)=0$。严格消费者同时核验两侧和公理白名单，监督联编耗时 98.84 秒，峰值 RSS 1,515,724 KiB。这一结论只涉及编号 0 的两个六维侧方程；整球分支延拓、方向及其余记录有各自的证明义务。[导数区间与唯一解](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterTube.lean) · [无假设严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasExactCentersRegression.lean)

### Seed 0 原始完成块的行列式和分支方向

取两侧方程解的六个单位相位 $v_j=e^{iz_j}$。发布侧矩阵 $S$ 的第一行为三个 1，第二、三行依次填入这六个相位。Lean 按全部六个置换核对其永久积和行列式，与发布的签名 $\operatorname{per}(S)\det(S)^2/\prod S_{jk}$ 对齐。把分子乘以分母的复共轭后，每步复数乘加都由有理中心、绝对误差构成的矩形包住。分母是单位相位的乘积，模长为 1。对原始方向编号 $o=+1$，水平整个闭球上的签名虚部严格位于 $(8.69,8.70)$，竖直整个闭球上的签名虚部严格位于 $(-8.70,-8.69)$。这也给出两个中心方程唯一精确根上的方向，以及 $B=S_h$ 和 $C=S_v^{\mathsf T}$ 的行列式均非零。[通用复区间和三阶矩阵恒等式](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasComplexBox.lean) · [原始相位到整管方向及唯一根](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterOrientation.lean) · [两个完成块的严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasOrientedCentersRegression.lean)

在同一固定 OQ 环境监督联编所有前置源码、实际数据、严格消费者和公理查询，耗时 137.52 秒，峰值 RSS 1,526,380 KiB。区间、永久积、方向、行列式与唯一根定理仅依赖三项标准公理。这个版本还未把中心延拓到原始四维椭球的全部 seed 相位。

### 发布相位极端记录的选择与可恢复重算

固定原始 2,775 条 seed 的方向字段全部是 $o=+1$；在每条记录内水平和竖直的签名才分别取正、负。用储存的 binary64 值作为精确有理数重建 $P_g(i,j)=P(i,j)-P(i,0)-P(0,j)+P(0,0)$，再对各侧六个初始相位、三个行差、四个 seed 相位及两个 seed 行差取绝对值最大值。在全部原始记录中过滤该量的两个极值，得到以下四个原始输入。所选极值针对发布的初始相位，后面的真零点仍由闭盒定理界定。[精确选择、输入摘要与全部方向计数](../notes/phase-atlas-center-extremes/selection.json) · [选择与重算程序](../experiments/check_atlas_center_samples.py)

| 选择 | 零基编号 | 精化后的对应侧最大绝对角 | 源两侧签名虚部的百分位外包络 |
| --- | ---: | ---: | --- |
| 水平最小 | 442 | 2.803738174 | $(8.33,8.34)$、$(-8.34,-8.33)$ |
| 水平最大 | 2547 | 6.280818272 | $(6.97,6.98)$、$(-6.98,-6.97)$ |
| 竖直最小 | 2132 | 2.780461335 | $(8.11,8.12)$、$(-8.12,-8.11)$ |
| 竖直最大 | 2479 | 6.282592739 | $(5.64,5.65)$、$(-5.65,-5.64)$ |

固定上游的原始 `wholeball_c1` 为四个样本分别重建两个 224 位中心及 Jacobian 管，并复核 `n_record≤n`。独立有理运算核对 48 个残差行、288 个导数条目以及八个方向；另跑 seed 0，与既有完整原始输入逐字段相同。五条共耗时 16.31 秒，驻留内存 441,756 KiB。进程已加载依赖后，每条 1.95 至 1.96 秒，线性外推一核心约 1.5 小时，未对其余记录计入验收。每条独立 gzip 带原始 seed 字段、固定上游版本及全部输入；`--resume` 重检摘要所指数据及谓词，临时文件写完才替换各自的输出。[四份固定样本](../notes/phase-atlas-center-extremes)

四个极端样本的八个六维侧方程现已分别形成无假设的内核定理。通用 `checked_oriented_root` 消费固定区间整数运算、两张相位系数绑定、真实残差、整个 Jacobian 管和源方向，结论是在原始闭盒中存在唯一满足方程、非零行列式和指定签名方向的六相位解。四份源数据都从固定摘要重导出，严格消费者逐定理拒绝白名单外的公理。本轮共核验八个定理，连同原有 seed 0，累计 5 个不同 seed、10 个实际侧根。四个新样本的全部前置源码、数据和消费者在 OQ 原锁下监督联编耗时 332.79 秒，用户态 222.94 秒，峰值 RSS 1,656,812 KiB。[通用根及方向定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasOrientedRootFromChecks.lean) · [四份 Lean 实例](../../../QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasSamples) · [八个定理的严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasExtremeCentersRegression.lean) · [确定性实例导出器](../experiments/export_atlas_center_records.py)

### 全部 2,775 条 seed 的双侧中心证书

对固定原始数据运行未修改的 `certified_side`，获取全部 5,550 个侧方程的中心、原始六维残差盒、36 项 Jacobian 管和近逆。中心专用运行的 224 位精度、两组种子相位顺序及预测点与发布的整球调用一致。五个原整球对照记录给出逐字段相同的两侧输入。每条数据独立检查原始 Newton 算术、真实正弦/余弦的有理双角充分条件、33,300 个残差行、199,800 个 Jacobian 项及规定方向。2,775 条全通过，无缺记录。单核耗时 664.17 秒，用户态 594.22 秒，峰值 RSS 441,560 KiB。根据这一批的外部有理运算，水平整管签名虚部百分位外包络的全局下端为 $0.53$（seed 2728），上端为 $9.86$（seed 1859）。[全量原始输入，13,675,740 字节](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f/pursuits/mub6/notes/phase-atlas-all-center-witnesses.jsonl.gz) · [逐行 SHA-256 和范围](../notes/phase-atlas-all-center-witnesses-manifest.json.gz) · [有序打包与输入身份检查](../experiments/pack_atlas_center_witnesses.py)

完整归档的 SHA-256 为 `0c1f95515080e3cc98b3d31a9caf7942e71b68f25a13c5c2feae3ffd944af6f2`。其中每行均保留精化的原始相位、整数尾数与二进制指数、Arb 端点、种子原始方向与标号，源索引为 0..2774。以下命令在隔离的 numpy 2.2.6、python-flint 0.9.0 环境重算全部有限输入。每个记录独立原子保存，运行中断后可加 `--resume` 逐项核身份和已有算术再继续。整批的当前证据为外部精确验证，内核逐实例实绩另为 5 个 seed 的 10 侧。

```bash
python -B pursuits/mub6/experiments/check_atlas_center_samples.py \
  --checkout /path/to/NoFourMUBS --output /tmp/oq-mub6-centers \
  --center-only --range 0 2775 --resume --keep-going
python3 -B pursuits/mub6/experiments/pack_atlas_center_witnesses.py \
  /tmp/oq-mub6-centers /tmp/all-centers.jsonl.gz /tmp/all-centers-manifest.json.gz
```

### 全域中心族的 Lean 输入与验收入口

固定 13,675,740 字节的紧凑证书后，全部 2,775 个原始记录模块均已实际生成，共 506,813,171 字节。生成耗时 144.26 秒，用户态 141.53 秒，峰值 RSS 32,204 KiB。每份记录有自己的两套精确参数、定点角度轨迹、六维方程、闭盒及方向。合成工具逐份核对路径、长度与 SHA-256，建立 44 个索引分组、一个公共族定义和一个总模块，共 2,821 个 Lean 源文件、510,251,707 字节。公开检验目标 `all_oriented_center_roots` 和 `all_center_unique_zeros` 对 $\mathrm{Fin}\ 2775$ 的原始 seed 索引与两种侧别全称量化。第二个命题断言方程零点在整个原始闭盒中唯一，对其他候选零点不附加方向条件。每一个具体分支都引用自己的源相位和已编写的数值证明项。全量生成及摘要已经完成，整套 2,821 个模块的内核构建尚待实跑。[全部记录模块摘要](../notes/phase-atlas-all-center-lean-inputs.json.gz) · [46 个合成模块摘要](../notes/phase-atlas-all-center-lean-collection.json.gz) · [记录导出器](../experiments/export_atlas_center_records.py) · [总定理生成器](../experiments/assemble_atlas_center_records.py)

在独立的 OQ 验证工作树中，以下命令可以复现完整源树。可用 `--start` 与 `--stop` 划分记录区间。全域合成会检查全部 2,775 份已生成模块。

```bash
notes=pursuits/mub6/notes
replay_dir="$HOME/.qatlas-lean-lib/tmp/mub6-center-replay"
mkdir -p "$replay_dir"
git show "cd5db8fd2e8320ae4b9f67730938f47196cea39f:$notes/phase-atlas-all-center-witnesses.jsonl.gz" > "$replay_dir/centers.jsonl.gz"
printf '%s  %s\n' 0c1f95515080e3cc98b3d31a9caf7942e71b68f25a13c5c2feae3ffd944af6f2 "$replay_dir/centers.jsonl.gz" | sha256sum -c -
mods=QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasBatch
python3 -B pursuits/mub6/experiments/export_atlas_center_records.py \
  --bundle "$replay_dir/centers.jsonl.gz" \
  --manifest "$notes/phase-atlas-all-center-witnesses-manifest.json.gz" \
  --output "$mods" --inventory "$replay_dir/center-inputs.json.gz"
cmp "$replay_dir/center-inputs.json.gz" "$notes/phase-atlas-all-center-lean-inputs.json.gz"
python3 -B pursuits/mub6/experiments/assemble_atlas_center_records.py \
  "$mods" "$replay_dir/center-inputs.json.gz" --receipt "$replay_dir/center-collection.json.gz"
cmp "$replay_dir/center-collection.json.gz" "$notes/phase-atlas-all-center-lean-collection.json.gz"
qatlib-env run --no-prepare -- lake build QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.AllOriginalCenters
```

### Seed 0 从点提升到真实四参数邻域

真实侧方程分成只依赖六个相位 $z$ 的部分和只依赖四个 seed 相位 $\theta$ 的部分。六相位 Jacobian 与 $\theta$ 无关。三张源 seed 指数行组的系数绝对值和至多为 4，由 $|\sin x-\sin y|, |\cos x-\cos y|\leq |x-y|$ 得到每行参数变化至多为 $4\|\theta-\theta_0\|_\infty$。按 $2^{-112}$ 的参数半径向外扩大原始中心残差盒，在原始 $Y$ 上重新作整数区间检查，可把真实 Newton 位移界扩大到 $\epsilon/2$ 且仍满足严格闭球不变性。原始 Jacobian 管和方向盒已经覆盖所有 $\|z-p\|_\infty\leq\epsilon=2^{-100}$。因此对于四维实参数立方体的每个点，两个真正的侧方程在各自相位闭盒中均有唯一的有向根，且两块行列式均非零；竖直方程用同一 seed 内角块的转置顺序。监督联编 `nearby_oriented_roots` 耗时 137.75 秒，峰值 RSS 1,534,944 KiB，公理仅见三项白名单。[四维邻域内的源方程结论](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterNeighborhood.lean)

上游整球 Hessian 定理先假定局部实解析的匹配 Hadamard 相位族，然后构造 21 维正规方向中的投影校正解。源 `wholeball_c1` 在线性化 $J$ 和冻结基 $X$ 上用 $W=((JX)^T(JX))^{-1}(JX)^T$，验证二阶预测器、统一压缩、两侧方向以及最终 $n_{record}$ 误差界。上游 4.33 Lean 的 `SeedBallCert.hC1` 把全椭球上的相位界作为输入。已有的 `NoFourMUBs.L1.completion_rowGram'` 与 `completion_colGram'` 可用于候选侧块及其可逆行列式，`NoFourMUBs.L1.FlatCircuits.W_zero` 与 `NoFourMUBs.L1.flat_of_W` 给匹配根的迫定右下块建立逐项单位模。实例还须把精确方程根接到源的候选 Gram 三元组和配对签名，构成实解析匹配 Hadamard 局部族，然后证明完整发布半径上的投影延拓及相位误差。[整球 Hessian 定理 §§1–4](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/theorems/Z_completion_hessian/Z_completion_hessian_return/THEOREM.md) · [原始计算](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py) · [匹配块的 Lean 实际消费](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/L1/Existence.lean) · [全椭球假设合同](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean)

精确导出原始 seed 0 的 16 个 binary64 框架系数，逐行证明 $\sum_j |M_{ij}|\leq2$。因此对原始 $\theta(w)=\theta_0+M_{th}w$，每个满足 $\|w\|_2\leq 2^{-113}$ 的实参数都落入上述四维参数邻域。Lean 同时验证该半径严格为正且小于发布的半径（binary64 的 0.1），并证明源坐标下的两侧有向根。完整严格消费者及公理审计耗时 170.23 秒，峰值 RSS 1,547,596 KiB。[原始框架与逐行证书](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedZeroFrame.lean) · [原始参数子椭球](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterEllipsoid.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasSideNeighborhoodRegression.lean) · [原始数值重导出](../experiments/export_seed_zero_frame.py)

### 从六个实方程到源完成的两个 Gram 候选

对任意参数 $t$ 和任意真实侧根 $z$，将六个实方程按 $3+3$ 组合为三个复方程。三个复和恰是相位块第 $(0,1),(0,2),(1,2)$ 个 Gram 元素的和；其余三个非对角元由共轭决定，对角元由单位模给出。新定理 `horizontal_gram`、`vertical_gram` 完整证明 $BB^*+EE^*=6I_3$ 与 $C^*C+E^*E=6I_3$；其中 $C$ 用转置种子的侧矩阵再转置，$E$ 是同一物理 seed 角块。$B$ 和 $E$ 的每一项都经 Lean 验证为单位模。对于源编号 0 的整个已证参数子椭球，`physical_side_candidates` 给出同一 $w$ 的两个根、原始两侧闭盒、实际完成块行列式非零、两项 Gram 等式和指定方向。严格消费者联编与公理查询耗时 151.44 秒，峰值 RSS 1,558,332 KiB。[两个实际源 Gram 条件及子椭球消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSideGram.lean) · [严格公理审计](../../../verification/QatlibOpenQuestionsTests/MUB6SeedSideGramRegression.lean)

远端单独导入命名目标 `QatlibOpenQuestionsTests.MUB6SeedAtlasExactCentersRegression` 的 Lake 构建也已通过。该窗口逐个核对确定来源提交 `c87690bf8d891caff14a0b95c54b376c1d411d8c` 的 19 个闭包文件，严格消费者通过时再次打印两侧闭盒唯一根的三项公理。其他同窗目标分别报告；job 总状态为失败，中心消费者有独立的成功标志和原始定理输出。[固定输入与分项目标回执](../notes/seed-atlas-independent-module-window-18590.json) · [Gitea 原始工作记录](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18590/jobs/22400)
