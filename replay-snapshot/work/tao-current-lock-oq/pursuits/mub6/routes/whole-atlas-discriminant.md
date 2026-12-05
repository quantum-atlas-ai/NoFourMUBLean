# 全部发布椭球的判别式严格下界

对第 $j$ 个种子，写 $B=rM_\theta$。原椭球上的参数可写成 $\theta=\theta_0+Bu$，其中 $\|u\|_2\le1$。计算逐项读取发布文件的四个中心角、16 个框架项与半径，均按原来的二进有理数解释。[精确核对程序](../experiments/check_atlas_strictness.py)

把原式 `seedR` 在四个相位及其共轭上展开，在单位圆上用逆元表示共轭。2,083 个整系数 Laurent 项中，正负频率成对。分别取实部、合并每一对，留下 1,042 个实模式，包括常数项。所得系数满足 $\sum_\nu |c_\nu|=5{,}038{,}848$，每个频率的四个整数分量都在 $[-4,4]$。用另一套整数多项式运算，在 $X^{9^4}-1$ 的商环中把第 $j$ 个变量送到 $X^{9^j}$，独立核对了全部系数。坐标范围可直接从电路读出。$s,t$ 分别只用前两个和后两个变量，$\rho$ 在前两个坐标上的幂次为 0 或 −1，在后两个坐标上为 0 或 1。于是三个平方模以及 $s\rho\bar t$ 的各坐标幂次都在 $[-1,1]$。在 $xyz$ 中，$x$ 和 $y$ 的坐标支撑不相交，所以 $\chi$ 的各坐标幂次都在 $[-2,2]$，最终 $R$ 的各坐标幂次介于 −4 和 4。这样九进制频率编码在此商环中一一对应。[原式与展开](../experiments/check_seed0_full_radius_strictness.py)

记 $a_\nu=B^\top\nu$，$z_\nu=\exp(i\nu\cdot\theta_0)$。用前 26 项 Taylor 多项式和 34 位网格计算四个中心相位，然后做精确复整数乘法，最后一次舍入到 $2^{-50}$ 得到 $Z_\nu$。每个输入角绝对值至多 4，单相位误差至多 $3/2^{35}$。每个字符中至多 16 个因子，因此
$$
 |z_\nu-Z_\nu|\le (1+3/2^{35})^{16}-1+2^{-50}\le \epsilon,qquad \epsilon=2^{-29}.
$$
[Lean 的稀疏 Laurent 算术](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasLaurentArithmetic.lean)已证明按频率合并、系数相消、乘法和共轭均保留字符求值。[源判别式的求值定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasLaurentDiscriminant.lean)把这一运算直接应用于发布判别式，证明对任意四个实角，稀疏电路的求值等于原式。[字符误差定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFourierCharacters.lean)已在内核证明上述 $2^{-29}$ 误差，覆盖四个带符号整数频率，负频率对近似相位取共轭。对所有 $u$，用 $Z_\nu$ 代替 $z_\nu$ 的总误差至多 $\epsilon\sum |c_\nu|$。

定义实有序张量 $T_k=\sum_\nu c_\nu\operatorname{Re}(i^kZ_\nu) a_\nu^{\otimes k}$，$0\le k\le4$。先在原四坐标求矩，再沿每个指标与 $B$ 收缩，可避免对每个种子重新逐频率展开四维多项式。对任意单位球方向，$k$ 阶项的绝对值至多 $\|T_k\|_F/k!$，因为 $\|u^{\otimes k}\|_2=\|u\|_2^k\le1$。沿纯虚轴，四阶指数 Taylor 多项式的余项至多为 $ |a_\nu\cdot u|^5/120$。于是
$$
 R(\theta_0+Bu)\ge T_0-\sum_{k=1}^4\frac{\|T_k\|_F}{k!}
 -\frac{1+\epsilon}{120}\sum_\nu |c_\nu|\|a_\nu\|_2^5
 -\epsilon\sum_\nu |c_\nu|.
$$
[通用 Fourier–Taylor 定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFourierTaylor.lean)已在 Lean 内核验证有限字符和的上述五阶余项、方向张量的 Frobenius 界，以及变换后有序矩与原方向幂的恒等式。[整球下界定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFourierBound.lean)将这些估计合并为上式。其输入是各模式的相位误差、变换后方向长度及一至四阶矩范数上界。定理对任意四维单位球方向成立，公理闭包为三条标准公理。

所有开方都通过整数平方比较向上舍入到 $2^{-40}$。权重、张量变换、五次余项与最终下界的比较只含整数或有理数运算。[半平面指数余项的现有 Lean 证明](https://github.com/quantum-atlas-ai/qatlib/blob/4e8ad0ff0c86d3f869146d488f93ab1a3eec961f/Qatlib/Papers/QLinearODE17/TaylorAnalysis/Theorem5Aux2.lean)

2026-12-03，以 Python 3 和 python-flint 在固定发布提交运行下列命令（`upstream` 指向 NoFourMUBS 检出），2,775 个种子的下界全部严格大于 $1/2$。最小下界来自原序第 2,728 个种子，约为 0.5299096297030953。原序矩、各阶上界与余项的 SHA-256 为 `ea9cd6fc24f40187d2deeedbf07d59ce4b56002e48d3165247c980c26ae1b96e`。另在原序 0、410、668、2050、2728、2774 六个种子上，直接在椭球坐标累加每个频率的张量，逐项重现相同的下界。[独立复核程序](../experiments/verify_atlas_strictness.py) 独立复核者另以基数 16 的无模 Laurent 运算重新展开源公式，并用 $BB^\top$ 的张量幂直接求矩的平方范数。该程序不导入主验证器，逐个重算全部 2,775 个种子，得到相同的端点摘要与最小精确分数。[独立全量实现](../audit/whole_atlas_discriminant.py) [Lean 端点表](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStrictEndpoints.lean)逐一核过全部 2,775 条整数下界，证明第 2,728 条取得全表最小值。[有理数比较](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStrictComparisons.lean)按原来的二进比例解释每条记录，证明所有记录扣除相位误差及余项后均严格大于 $1/2$。[导出器](../experiments/export_strict_endpoints.py)从发布文件可逐字节再生 Lean 表。全体种子的实际四个角和框架如何在 Lean 中逐条导出这些端点，以及 C1 的匹配相位包络，仍待核验。

```bash
python3 -B pursuits/mub6/experiments/check_atlas_strictness.py
python3 -B pursuits/mub6/experiments/check_atlas_strictness.py --seed 2728
python3 -B pursuits/mub6/experiments/verify_atlas_strictness.py "$upstream"
python3 -B pursuits/mub6/audit/whole_atlas_discriminant.py pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz
```

Lean 4.35 已审计有理字符求值器 `FourierPhaseGrid.error`。四个实角分别满足绝对值不超过 4、模式总次数不超过 16 时，发布的 26 项计算、34 位网格与末次 50 位舍入得到的复数和真实字符相差至多 $2^{-29}$。其公理闭包为 `propext`、`Classical.choice`、`Quot.sound`。源码 SHA-256 为 `06d4e01d111a6e9191cf6ea56312050d6cbf80c31d55ac814883216b78504437`，编译对象为 `c4279d85aa1b42aea6fcb7858fece4d29d750b72f442e8cee0e9716f96cc5d54`。[有理求值与误差定理](../formalization/joint/MUB6Joint/FourierPhaseGrid.lean)

## 匹配代表的侧块取向

对首行、首列均为 1 的三阶单位相位块，`SideSigns.spectrum` 把 permanent 乘行列式平方、再乘全体分量乘积的共轭所得复数的虚部，精确写为 24 个正弦之和。定理对四个自由弧度坐标的任意实数取值成立。Lean 使用原有 Laurent 有序合并证明共轭差的系数恒等式，公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。本次源码 SHA-256 为 `3dd6aff63e8530d32e6f26ec6fac753d852ad66ddd6f2a12de9a4496166d4ed3`，编译对象为 `2c073e6836f60fbc87d09decedf51cb0ad46690fd56d2ebcf9525959458cfd4c`。四个种子各自两个侧块在整个包络上的符号界仍需逐项核验。[频率表和精确展开](../formalization/joint/MUB6Joint/SideSigns/Spectrum.lean)

对上述 24 项，`summed_lower` 先沿每个实坐标合并线性导数，再用单项余项界控制整个和。`physical_sign` 将这条界用于原有理数见证的四个切向坐标和九个侧块法向分量，得出整个指定管状邻域内的侧块取向不等式。调用仍需对应的三角函数轨迹和正余量证书。上述三个证明均通过 Lean 4.35 的标准三公理审计。物理坐标模块源码 SHA-256 为 `213ba75e285d7a86ab3b067635934f427666907b9d392973869525c627c4d303`，对象为 `a8ba92449b8c81644e4b3432c0ba5850dbc7f0c9b7db967489704c862224f4a0`。[误差传播](../formalization/joint/MUB6Joint/SideSigns/Box.lean) · [有理数判据](../formalization/joint/MUB6Joint/SideSigns/Bounds.lean) · [侧块相位坐标](../formalization/joint/MUB6Joint/SideSigns/Physical.lean)
