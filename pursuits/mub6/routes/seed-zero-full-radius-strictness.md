# 编号 0 的整个发布椭球满足严格种子判别式

对发布的零基 seed 0，设 $\theta=\theta_0+M_{th}w$，其中输入表的 16 个 binary64 系数及半径 `0x1.999999999999ap-4` 均按精确有理数解释。下面的解析估计和整数程序给出 $\|w\|_2\le r$ 时 $R(\theta)>259$。这里 $R$ 是上游 `Step2.seedR`，这一项对应 `SeedBallCert.hC1` 的严格域条件。原椭球上的匹配矩阵和相位误差界仍有独立的证明义务。[上游判别式定义](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/Step2/Statements.lean) · [精确运算](../experiments/check_seed0_full_radius_strictness.py) · [固定回执](../notes/seed0-full-radius-strictness.json)

记 $p_j=e^{i\theta_j}$。程序将 $S=-(1+p_0+p_1)$、$T=-(1+p_2+p_3)$、$B=-(1+p_2\bar p_0+p_3\bar p_1)$ 代入源式；共轭在单位环面上使 Laurent 指数取负。按原式依次算 $X=|S|^2$、$Y=|T|^2$、$Z=|B|^2$、$P=X+Y+Z$、$J=2\mathop{\rm Re}(SB\bar T)$、$G=27-3P+J$、$\eta=9-P+J$ 和 $\chi=XY+XZ+YZ-XYZ-(P-9)(P-18)+(P-15)J$，最后得到 $R=4G^2\eta-\chi^2$。合并同指数之后有 2,083 个整数 Laurent 项，系数绝对值之和为 5,038,848，反射对称检查 $c_{-\nu}=c_\nu$ 通过。

设 $z_\nu=e^{i\nu\cdot\theta_0}$、$a_\nu=M_{th}^T\nu$。对 $\sum_\nu c_\nu\mathop{\rm Re}(z_\nu e^{it a_\nu\cdot w})$ 在 $t=0$ 作四阶 Taylor 展开，并在 $t=1$ 求值。其 $k$ 阶张量为
\[
 T^{(k)}_{j_1\ldots j_k}=\sum_\nu c_\nu\mathop{\rm Re}(i^kz_\nu)\prod_{s=1}^k a_{\nu,j_s}.
\]
$\|w^{\otimes k}\|_F=\|w\|_2^k$。逐项 Cauchy–Schwarz 给出第 $k$ 个 Taylor 项绝对值至多 $r^k\|T^{(k)}\|_F/k!$。对每个频率，五阶导数的绝对值至多 $|a_\nu\cdot w|^5$，这是因为 $|z_\nu|=1$。实变量 Taylor 定理因此将全部余项界定为 $\sum_\nu |c_\nu| (r\|a_\nu\|_2)^5/5!$。

起始四个种子相位的正弦、余弦由 550 位双角轨迹界定。复数乘法采用有理矩形，每次将中心向下舍入到 $2^{-80}$ 并把误差向外加足一单位。重复指数的张量项用多项式系数 $k!/\prod_b m_b!$ 计其重数；在不涉及开方的平方不等式上逐阶核验 Frobenius 界。余项中的欧氏范数用整数平方根计算 $2^{-32}$ 网格上的向上界，并再次核对其平方。中心下界严格大于 $302$，四个缩放张量的上界依次为 $20,5,1,1$，余项严格小于 $16$，从而 $R>302-20-5-1-1-16=259$。原始严格有理端点及系数表摘要保存在回执中。

2026-12-01 的确定性 Python 整数／有理验证耗时 5.12 秒，峰值 RSS 441,932 KiB。现有核内通用双角定理覆盖所用的基本三角余项原理。本项的 Laurent 恒等式、全体实际张量和该椭球上的最终严格判别式尚未组成 Lean 内核定理。

## 用 256 个仿射格包住更大的参数立方体

另一条检查覆盖 $|w_i|\le r$ 的完整立方体。每轴四等分，每个小格用四个共享的归一化变量 $u\in[-1,1]^4$ 表示。一个中间量以有理常数、四维梯度和标量余量表示；乘法保留两个一阶项，对中心误差和余下乘积作绝对值估计。这样同一参数在不同中间量中的一阶变化能在最终的 $R$ 表达式中抵消。相位的局部仿射包络使用原相位的双角证书、小角二／三次 Taylor 界和整格上的一阶变化余项。通用的有理乘加、三角仿射包络、从算术表达式到真实上游复数多项式的等式已完成 OQ 原锁 Lean 联编。[仿射算术](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasAffineArithmetic.lean) · [相位包络](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasAffinePhases.lean) · [原始判别式和表达式可靠性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStrictPolynomial.lean)

外部精确有理运算的 256 个格全部通过 $R>19$，最差格索引为 $(3,0,3,3)$，向下舍入至 $2^{-32}$ 的下界为 $85174953468/4294967296$。2026-12-01 该检验耗时 13.65 秒，峰值 RSS 441,268 KiB。[实际 256 个输入的精确重算](../experiments/check_seed0_affine_strictness.py) · [全部格的有理下界回执](../notes/seed0-affine-strictness-cells.json)

### 原始种子 0 的连续全称内核结果

`SeedAtlas.Affine.Seed0.full_source_cube` 对每个满足 $|w_i|\le r$ 的真实四维参数证明 $R(\theta_0+M_{th}w)>19$。由 $|w_i|\le\|w\|_2$ 得到 `full_source_ellipsoid`。Lean 直接从该记录的四组已核三角轨迹取出基点，逐项使用精确二进制有理矩阵和半径。每个坐标划分四段，16 个独立的核规约窗口共检查 256 个格，再用实数区间分割定理覆盖所有参数。用 $R>19$ 可直接取得原合同的严格性 $R>0$。整椭球上匹配完成矩阵的相位误差仍需验证。[实际椭球与全称定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFullStrictSeed.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6FirstFullEllipsoidStrictRegression.lean)

2026-12-01 使用 OQ 锁定 Lean 4.35.0、真实源声明及严格消费者，在共享池单核、4 GiB 下联编通过。输入 SHA256 为 `9f900e6cf017e765234e844cd57df2e52791aecee6a233e24e29ba95d74ec964`，耗时 402.94 秒，峰值 RSS 2,698,984 KiB。严格消费者对仿射乘法、相位包络、上游多项式等式、全立方体与整椭球定理逐一核公理闭包，均仅使用 `propext`、`Classical.choice`、`Quot.sound`。

### 2,775 个整球共用的 21 维正规坐标

上游的 `wholeball.py:geometry` 把四个种子坐标及 21 个自由坐标投影到行列均值为零的相位规范，并令 $X=h(E_{\rm free})T$。原始 `wholeball_basis.json` 的 SHA256 为 `a201d41d0579d79b6f67077b8b2222878a3f54cc781395feb29b7449e7c29cd3`。441 个系数的公共二进制分母为 $2^{58}$。Lean 从整数分子重建真实矩阵，核验一个小整数左预条件矩阵与分子的乘积严格行对角占优，再用 Gershgorin 定理得到 $\det T\ne0$。选择矩阵与原资料的 21 个索引同序。[原始数据与变换](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball_basis.json) · [可重放的精确生成器](../experiments/export_atlas_frozen_basis.py)

对任意 $6\times6$ 实相位矩阵，去相位消去行均值、列均值与总均值，满足 $L_{25}h=L_{25}$。于是四个种子列在种子坐标上构成单位阵，21 个正规列在种子坐标上的读数全为零，而在其余 21 个坐标上的矩阵恰为 $T$ 且可逆。四个种子与 21 个自由坐标覆盖全部 25 个内点。该结论核定原算法的冻结基输入。各个种子对应的 $A=JX$、$A^TA$ 可逆性和预条件 Hessian 界仍须单独证明。[实际矩阵和全称定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFrozenBasis.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6FrozenNormalBasisRegression.lean)

### 首球正规校正的压缩余量、相位预算与解析延拓

重新运行未改的上游 `wholeball_c1`，保留 224 位 Arb 原运算的 20 个标量的精确 dyadic 上下端点。用各项向上的端点重新做精确有理计算，得到 $b_0\approx0.000507938379$、$q\approx0.182550901$、$\tau\approx0.000621814852$，并在内核中证明 $b_0+q\tau<\tau$（余量约 $3.6361\times10^{-7}$）。所存中心与切向架的最终误差表达式为 $\beta r^2/2 + x\tau + e_P + r e_U<0.0072$，源记录允许的 $n>0.0096$。[未改原验证器](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py#L279-L337) · [捕获与精确重算](../experiments/capture_wholeball_scalar_bounds.py) · [原始端点](../notes/seed0-wholeball-scalar-witnesses.json) · [实际 Lean 数值](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasWholeBallScalarData.lean)

`Bounds.unique_projected_zero` 将以上已核数字接入闭球 Banach 定理。严格消费者用原来的四维、21 维欧氏范数证明，在投影函数及其导数满足对应估计时，对每个参数都有唯一校正根。`Bounds.stored_phase_error` 将实际三项范数界组合成原相位预算。`vanished_germ_on_closed_ball` 证明，只要完整的 Gram 残差在中心邻域为零、在开球实解析且在闭球连续，它就在整个闭球为零。这覆盖原说明中从投影零解恢复完整方程的恒等原理环节。源记录具体的残差、导数及谱范数上界，以及匹配局部 germ 与解析性，仍分别需要绑定。2026-12-01 共享池单核实测联编和严格消费者通过，223.35 秒，峰值 RSS 1,382,672 KiB，公理闭包仅三项标准公理。[定理与前提](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasWholeBall.lean) · [原维数严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6WholeBallScalarRegression.lean)

### 原存储相位全邻域的正规 Gram 可逆性

设 $P$ 是编号 0 记录的原始 36 个 binary64 相位，$q$ 是任意真实 $6\times6$ 相位矩阵，逐项满足 $|q_{ik}-P_{ik}|\le2^{-14}$。先对 $q$ 作去相位，再沿上游冻结矩阵 $X$ 的 21 个水平列改变相位，取十五组行内积的实、虚部作为 30 个输出。`gramCurve_frozen` 对每一组坐标证明 $A=J(q)X$ 的条目确为改变量的一阶导数。`first_normal_gram` 对这个连续闭邻域证明 $A^TA$ 正定、行列式非零，并证明 $((A^TA)^{-1}A^T)A=I_{21}$。特别地，$q=P$ 无条件满足该命题。[原坐标与逐列微分](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStoredJacobianGeometry.lean) · [连续全称与实际中心点](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStoredJacobianFirst.lean)

未冻结坐标中的行导数为相应正弦或余弦减去六列均值，再乘以两行的坐标选择差。在原 $P$ 处有 76 个不同的四项相位和，每个和用 84 位整数进行 16 次经核双角运算。精确整数左预条件子的最大行绝对和为 $312/64$；乘以有理参考矩阵后的单位矩阵误差行和至多 $354551/1572864$。相位扰动的三角 Lipschitz 界将整个邻域的实际矩阵放入逐项半径 $1/256$ 的区间。Gershgorin 给出左乘积可逆，结合已核的冻结基可逆性得到 $A$ 满列秩和 Gram 左逆公式。[精确生成器](../experiments/export_wholeball_stored_jacobian.py) · [区间与 Gram 可靠性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalGram.lean) · [完整实际三角输入](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasStoredJacobianData.lean)

另外，从未改的上游运行捕获其 $30\times21$ 中心 $JX$ 的 630 个 224 位 Arb 条目区间。它们逐项落入另一份 $1/256$ 区间，后者的严格内核定理对所有区间内实矩阵给出相同的 Gram 左逆结论。解析邻域的结果与该数值采样可以分别重放。将由两侧精确根迫定的全部 36 个复数中心值绑定到这个邻域或对应条目区间仍是独立任务。[原中心矩阵输入](../notes/seed0-wholeball-normal-jacobian.json.gz) · [上游重跑与提数](../experiments/capture_wholeball_gram.py) · [实际区间消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalGramData.lean)

2026-12-01 OQ 原锁 Lean 4.35.0 在共享池单核、4 GiB 限额下以 `warningAsError true` 从源联编，181.83 秒、峰值 RSS 3,265,836 KiB。联编输入 SHA256 为 `81fa849eb6e4f0a09d602a083274ae8e00d80c6cb87117cabc71940fa5fbf0d1`。严格消费者直接使用源坐标导数以及真实 $P$ 的 Gram 左逆，相关定理只依赖三项标准公理。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6StoredNormalGramRegression.lean)

### 全部相位矩阵共同使用的二阶和三阶导数界

上游整球附录方程 (2) 要求 $\|D^2\Phi\|\le2\sqrt3$、$\|D^3\Phi\|\le2\sqrt6$。现用真实的十五组行内积、每组的六个复指数和证明这两个界对所有 $6\times6$ 实相位矩阵都成立。`gramCurve_derivative` 确认沿真实相位矩阵方向的一次微分在每项乘 $i(v_{ak}-v_{bk})$，`d2_gram`、`d3_gram` 对任意给出的两个或三个方向取得相应的混合导数。实部、虚部各算一次的 30 维平方范数恰等于十五个复数模平方的和。[全部源行次序、微分和全局估计](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasGramVariation.lean) · [上游全域 Hessian 附录](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/theorems/Z_completion_hessian/Z_completion_hessian_return/THEOREM.md)

对任一方向 $v$ 及行对 $p=(a,b)$，将 $e_p(v)=\sum_k(v_{ak}-v_{bk})^2$ 与全矩阵能量 $E(v)=\sum_{ik}v_{ik}^2$ 比较。求和恒等式给 $\sum_pe_p(v)\le6E(v)$，单对满足 $e_p(v)\le2E(v)$。对每一行对做 Cauchy–Schwarz 后按行对求和，二次与三次平方范数的上界常数分别为 12 和 24。开方后得到附录所需常数。2026-12-01 原锁 Lean 4.35.0 在共享池单核、4 GiB 限额下打开全源 `warningAsError true`，通用定理及严格消费者 57.47 秒联编通过，峰值 RSS 1,308,312 KiB。此结果覆盖所有源记录使用的未投影算子；每个实际左逆 $W$ 的范数以及局部高阶预测误差需分别核验。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6GlobalGramDerivativeRegression.lean)

### 两个精确侧根、完整 36 个复数元素与中心正规左逆

`exact_two_roots_normal_gram` 在 Lean 中选出实际水平和垂直方程的两个根，使用各自的 $B,C$ 以及发布中心 $E$，按上游公式迫定 $D=-CE^*(B^*)^{-1}$。对由这四块组成的真实 $H$ 定义 15 个行对的实虚导数，每列都沿原 21 个冻结正规方向直接微分。已核结论为 $A=J(H)X$ 的 $A^TA$ 正定、行列式非零以及 $((A^TA)^{-1}A^T)A=I_{21}$。这一步把前节的参考相位邻域推进到由精确方程根确定的中心本身。[真实块的全称包络](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasActualCenterBlocks.lean) · [导数与存在性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasExactCenterGram.lean)

验证器从未改的上游运行截取 36 个中心复数及 9 个近似逆元素，分别舍入到 $2^{-31}$。靠核内三角轨迹约束前三块中每个实部、虚部的误差 $\le2^{-29}$，然后以 $D_0,Y$ 为候选检查 $R=-CE^*-D_0B^*$ 与 $I-B^*Y$。源输入给出的复矩形模上界分别都小于 $2^{-20}$ 与 $1/24$，每个 $|Y_{ij}|\le1$。等式 $D-D_0=RY+(D-D_0)(I-B^*Y)$ 与逐行最大模比较给出全部 9 个迫定值的复数模误差 $\le2^{-18}$。36 个复数都已进入 $2^{-18}$ 坐标矩形，逐项检查 $H_{ak}\overline{H_{bk}}$ 的实、虚部验证真实正规矩阵所需的输入。[真实数值输入](../notes/seed0-forced-completion-points.json) · [原运算提取与定点化](../experiments/capture_wholeball_completion.py) · [正规校正的四块界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasForcedCompletion.lean)

已知 $BB^*=6I-EE^*$、$C^*C=6I-E^*E$ 且 $B,C$ 可逆时，完整矩阵还满足 $HH^*=H^*H=6I$。证明先将 $E^*B+C^*D$ 右乘 $B^*$ 化为零，再利用 $(CC^*+DD^*)C=6C$ 和 $C$ 可逆得到最后一个行块；列等式随即成立。精确双侧根在原坐标半径 $2^{-113}$ 的整个子椭球上提供了这一假设的实例。右下角九个元素各自的单位模仍须结合匹配平坦性，整半径上的相位误差也仍须独立验证。[完整矩阵行列正交性](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCompletionGram.lean)

2026-12-01 锁定 Lean 4.35.0 在共享池单核、4 GiB 限额下开启全源 `warningAsError true`，相同输入 SHA256 `14f9514960d94392ee3f762fe0ef0167bd28394ad37014a509f768eca58958cd` 通过。墙钟 233.93 秒，峰值 RSS 3,331,544 KiB。严格消费者逐项核对迫定块、完整矩阵、正规导数与两根结论，公理仅 `propext`、`Classical.choice`、`Quot.sound`。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6ExactPhysicalGramRegression.lean)

### 以 $J U_0$ 验证第一条切向架的数值实验

从未改动的上游 `wholeball_c1` 重放原模型，提取 $Z_0\approx-WJVM_{th}$ 的 21×4 个有理数，分母统一为 $2^{32}$。令 $U_0=VM_{th}+XZ_0$。由 $WJX=I_{21}$ 可得 $U_e-U_0=-XWJ U_0$，其中 $U_e=(V-XWJV)M_{th}$ 为原本需要逼近的切向架。核对 $J U_0$ 时，程序使用已经核过的 36 个复数坐标矩形，并逐项乘所处行对的相位导数方向。冻结基的 Gram 最大绝对行和与 1 之差约为 $4.78\times10^{-15}$，这给出 $\|X\|_2\le1+10^{-12}$ 的有理充分条件。全体 120 个 $J U_0$ 条目给出 $\|J U_0\|_F\le69/500000$，而 $\|U_0-U_{\mathrm{stored}}\|_F\le2^{-28}$。在 $\|W\|_2\le8/5$ 下，以上量合成的切向架误差严格小于 $1/4000$。[精确计算](../experiments/check_first_tangent_error.py) · [原始提议捕获](../experiments/capture_wholeball_tangent.py) · [固定数值输入](../notes/seed0-normal-tangent-proposals.json.gz) · [有理数回执](../notes/seed0-tangent-error-arithmetic.json)

2026-12-01 分别重跑原程序与独立有理检查，两份输出均逐字节复现。提议数据 SHA256 为 `eab010d5a006c0df3d51d0846e08d0e5df8db4c95644828e5eef16f8d57c5e1a`，回执为 `0925d066d30934388ef4dc88cd288d82f78790c23224294653f096cdd7d24896`。本节记录外部精确算术；实际切向架误差的 Lean 定理须同时消费 $X,W,J,U_0$ 的核内一致性证据。提议档另保留原运行给出的 21×16 个正规 Hessian 系数。

### 原始 4.33 工程内的匹配 Hadamard 完成

OQ 的两份消费者直接导入固定上游的 `NoFourMUBs.L1.Existence` 与 `NoFourMUBs.SeedAtlas.Seed`。`positiveMatched_on_parameter_ball` 在给定参数球上逐点从 $0<\operatorname{seedR}$ 推出 +1 方向匹配 Hadamard 矩阵的存在性。`positiveMatched_of_specified_side_triples` 则保留所给的两组侧行。在六个源三元组、四组单位模与水平、垂直符号满足假设时，定理推出原公式所迫定的完整矩阵是 Hadamard，并在给定种子处满足 +1 匹配。其右下块的逐项单位模来自发布的 `F_valid`、`W_zero` 和 `flat_of_W`。[参数球消费者](../formalization/PublishedStrictSeedExistence.lean) · [指定侧行的实际完成消费者](../formalization/PublishedSpecifiedSideCompletion.lean) · [上游匹配存在性](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/L1/Existence.lean)

2026-12-01 在原工程、Lean `v4.33.0-rc2`、NoFourMUBs `827b48379bf52fc0272654afe54f682f7eb77036`、hadamard `57b03025ecbe259e474281f49e201ea7cb474e34` 下，对命名模块 `NoFourMUBs.OQ.PublishedStrictSeedExistence` 与 `NoFourMUBs.OQ.PublishedSpecifiedSideCompletion` 逐个编译。Lake 第 8902 与 8903 项分别成功，耗时 336 秒与 28 秒，严格公理检查及打印的依赖闭包均只有三项标准公理。输入 SHA256 分别为 `cc3fa40d043a0b55dc155f7fb017147144d78cd47c176cd2f4d05067758527bd` 和 `22011903ca5f8b261387405747b582aab6531e79ad063ac0feff920714a0efa8`。同批另外两个目标的诊断不影响这两项模块的成功回执。在 OQ 4.35 数据定理与 4.33 的指定侧行消费者汇成一次端到端 replay 之前，实际首种子中心的匹配平坦性须继续按工具链分别记录。

### 原矩形 Jacobian 盒中的 Gram 左逆范数

取未改原运行给出的 $30\times21$ 正规 Jacobian 的 $2^{-12}$ 网格参考矩阵 $M$。Lean 用全部 21 个正有理主元与 441 个条目恒等式证明 $M^TM-(9/16)I=LDL^T\succeq0$。于是 $\|Mx\|_2\ge3\|x\|_2/4$。对于每项误差 $|A_{ij}-M_{ij}|\le1/256$ 的任意真实矩阵，Cauchy–Schwarz 给出 $\|(A-M)x\|_2\le(26/256)\|x\|_2$，从而 $\|Ax\|_2\ge5\|x\|_2/8$。规范左逆 $W=(A^TA)^{-1}A^T$ 的最小二乘残差满足 $A^T(y-AWy)=0$，故 $\|AWy\|_2\le\|y\|_2$ 并且 $\|Wy\|_2\le(8/5)\|y\|_2$。这是对整个真实矩阵盒的算子范数界。[精确 LDLᵀ 生成器](../experiments/export_wholeball_gram_lower.py) · [21 个主元和分解见证](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalGramLowerData.lean) · [规范左逆的欧氏范数证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalInverseBound.lean)

2026-12-01 在 OQ Lean 4.35.0 共享池单核、4 GiB 限额下，实际数值、分解及 `inverse_norm` 从源联编通过，整个定理只依赖三项标准公理。耗时 140.71 秒，峰值 RSS 3,445,268 KiB。联编输入 SHA256 为 `d7c71eb1003c4e8bddc1bd939be9f20c3e792cc919ba60f96341596a2073d927`；实际分解源文件 SHA256 为 `2605e98c6b945cec27926234f361b8448fb3d670c197da27786cdd27bdbcc3ee`。此前已核中心的截面 Gram 可逆性仍然有效；将该真实中心接到**这一**源矩形盒的定量界另由精确输入的消费者核验。

### 首种实际中心的两支解析函数和相位规范

对第 0 条种子的两个方程组，把参数和未知量同时作为实变量。原左右近逆收缩界使中心实际根的导数可逆。解析隐函数定理随后给出原四维参数某一公共邻域上的实解析函数 $h,v$。二者分别解原方程与转置参数的原方程，保留两个行列式非零和相反符号，并使迫定的完整矩阵满足两侧 Gram 等式。[实际两支定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalGerm.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6AnalyticSideGermRegression.lean)

对原中心双侧闭盒中的任意两点，36 个迫定矩阵元素均落在对应参考相位的距离 $1/8192$ 内。取邻近的实相角，逐项得到 $H_{ij}=|H_{ij}|\exp(iq_{ij})$。双中心化是 Frobenius 范数下的收缩，因此双中心化相角到上游实际存储矩阵的 Frobenius 距离至多 $11/5000$。放宽该参数与三阶项至 $8$ 后，整球的有理标量判据仍通过。将这一中心相角表示用于原矩阵全部元素的平坦性，仍需要九个迫定元素的单位模证明。[实际相位规范](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterGauge.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PhysicalCenterGaugeRegression.lean)

2026-12-01 在 OQ Lean 4.35.0 共享池单核、4 GiB 限额中，按各源独立作用域联编两项证明和消费者，输入 SHA256 为 `9722b0fd1f6c751633e3115324ce76db006a510ca8d87e9d2da95e43125e326f`。用时 223.51 秒，峰值 RSS 3,449,864 KiB。消费者严格检查的声明均只依赖三项标准公理。

### 实际中心的规范左逆及投影二阶、三阶界

把两个侧闭盒给出的 36 项复数矩形与 21 个冻结方向相乘，得到真实 $30\times21$ 正规 Jacobian 对原参考矩阵的逐项误差至多 $1/256$。21 个 LDLᵀ 主元给出的 $8/5$ 规范左逆范数界因此适用于真实 $W$。对于任意相位矩阵和实方向，把 Gram 二阶、三阶表达式的 15 个复值依原顺序打包为 30 个实数，所得投影的欧氏多线性界分别为 $6$ 和 $8$。把三阶界放宽到 $8$ 后种子 0 的整球有理判据仍通过。高阶预测框架与原存储二阶模型的误差仍须接入核验。[真实左逆](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalInverse.lean) · [投影变化界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasProjectedVariation.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PhysicalProjectedDerivativeRegression.lean)

2026-12-01 在 Lean 4.35.0 单核、4 GiB 限额下，按各源独立作用域联编通过。输入 SHA256 为 `75eb3ecd2dde7889eb061d3a8a3bdd6b5a4289ef72b134dfb44be5bf9e7ddeaa`，耗时 345.88 秒，峰值 RSS 3,987,632 KiB，实际数值界与连续投影各声明均通过标准三公理检查。

### 上游匹配平坦性证书的四个指定行

对上游种子 $p_i=\operatorname{Circle.exp}(\theta_i)$，把横向六维根 $h$ 的前三个、后三个相位指数分别组成 $x,y:\operatorname{Fin}(3)\to\mathbb C$，同法从纵向根 $v$ 构造 $x',y'$。每个相位的 normSq 等于 1。横向 Gram 矩阵的 $(1,0),(2,0),(2,1)$ 元给出原生 $s_S(x)=s_h$, $s_S(y)=t_h$, $r_S(x,y)=r_h$，第三式采用 $r_S=\sum_jy_j\overline{x_j}$ 的顺序。转置种子交换第 1、2 号参数，得到纵向的 $s_v,t_v,r_v$。上游 $T_S$ 是这里 $\psi$ 的相反数，因此横向要求 $\Im T_S<0$，纵向要求 $0<\Im T'_S$。这六个复数矩条件、四个整行单位模条件和两个严格符号即为原核验证匹配定理的点态输入。[上游精确参数](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/L1/FlatBridge.lean) · [指定行的原锁定理](../formalization/PublishedSpecifiedSideCompletion.lean)

原生 $H$ 用 $\operatorname{Fin}(3)\oplus\operatorname{Fin}(3)$ 编号。OQ 以 $\operatorname{finSumFinEquiv}^{-1}$ 同时重标行列到 $\operatorname{Fin}(6)$。右下块为 $-CE^*(B^{-1})^*$，与 OQ 的 $-CE^*(B^*)^{-1}$ 逐项一致。原锁 4.33.0-rc2 下的符号电路能将这些输入送至原矩阵的全部单位模条件及正取向匹配。将上述 4.35 实际数据证明和原生平坦性电路在一个工具链中联编，是把二者合成该数据实例的剩余验证。[原生有限补全](https://github.com/mateocardeneswuttig/all_hadamard_matrices_in_dimension_six/blob/57b03025ecbe259e474281f49e201ea7cb474e34/Hadamard6/FiniteDilation.lean)

2026-12-01 的 4.35 内核从两侧闭盒的真实根推出全套四行参数，并证明邻域中同一组解析四行逐点满足所有参数、真实矩阵逐项等于原生布局的重编号。分源作用域严格联编输入 SHA256 为 `c6c113a1a5c82bd406feaf03975961ddbf91dbcaad5737fef5a1779b621a885f`，在单核、4 GiB 限额下耗时 146.30 秒，峰值 RSS 1,759,644 KiB。公理白名单通过。[四行实际输入](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSpecifiedSides.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SpecifiedSidesRegression.lean)

### 全部正规方向的欧氏伸长率

从发布的共同冻结基和精确双中心化公式恢复 36×21 个有理坐标。Lean 逐项验证每个展开系数与上游种子方向一致，并核对 21×21 个 Gram 元与单位矩阵的绝对差各不超过 $10^{-12}$。将误差二次型用 Cauchy–Schwarz 放大至 $21\cdot 10^{-12}$ 后，得到对任意 21 维实向量 $v$ 的 $\|Xv\|_2\le(1+10^{-10})\|v\|_2$。所有 2,775 个种子共用这一框架。2026-12-01 在 4.35 单核、4 GiB 限额通过分源作用域联编，101.85 秒、2,088,308 KiB，严格三公理白名单。联编 SHA256 为 `68c2bdd5f7a48df02ef29380f8aeb774d0ee7f412120f90b1f748e0fa2ba9a88`，数值模块 SHA256 为 `2464980b6f83d30211bbff0ca79436b0c109cb6ef90f0c3d97c95c9ec529e032`。[原始数值生成](../experiments/export_frozen_horizontal_frame.py) · [完整框架界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFrozenFrameNorm.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6FrozenNormalFrameNormRegression.lean)

### 首种子的二阶预测框架

设 $Z_2$ 是 21×16 个发布程序的定点二阶近似系数，$H_{2,0}=XZ_2$。在原矩阵的全部 36 个复数矩形上，以 $U_0$ 作为一阶近似，逐项核对 30×16 个二阶残差。真实正规导数为 $A=JX$，复数相位差使用 $H_{ik}\overline{H_{lk}}$。严格有理计算给出 $\|AZ_2+D^2F[U_0,U_0]\|_F\le 201/10^6$。对 $U_0$ 和 $H_{2,0}$ 的 Gram 矩阵分别验证 4 个与 16 个严格正的有理 Schur 主元，确定其算子范数至多 $1.000001$ 和 $1.313$。$U_0$ 的 Frobenius 范数至多 2。[有理计算](../experiments/check_first_hessian_error.py) · [全部主元和范数证据](../notes/seed0-quadratic-frame-arithmetic.json)

从 $WA=I$ 和真实二阶框架 $H_2=-XWD^2F[U_e,U_e]$ 可得误差界。若 $\|U_e-U_0\|_F\le 1/4000$ 且中心为单位模相位，则 $\|D^2F\|\le 2\sqrt 3<7/2$。按 16 对列求 Frobenius 范数，双线性扰动至多 $(7/2)(1/4000)(4+1/4000)$。再用已核的 $\|X\|\le 1+10^{-10}$、$\|W\|\le 8/5$ 可得 $\|H_2-H_{2,0}\|_F<0.005922$ 和 $\|H_2\|_2<1.319$。将 $u=1.000251,\beta=1.319,x=1+10^{-10},L_3=8$, 中心与切向间隙 $0.0022,0.00025$ 代入原标量条件，得到相位包络上界 $0.009441815$，原预算为 $0.009646268$。此处 $c,d,a_2,L_{3a},t_3,t_4,L_5$ 仍取原见证，其与实际导数和预测高阶项的算子界须另证。2026-12-01 双次从原输入重放得到相同 SHA256 `7a46ee3a647c603d2dbbc945ffbad7ad234735ed7f0fd2c4885a0b4a3d437c0c`。二阶残差、Gram 主元以及上述二阶推导目前属于独立有理计算与数学推导。

### 首种子真实切向架的内核误差界

对原始双侧闭盒中的每对点，Lean 从其真实 $H$ 及 $J$ 出发，验证 $U_e=(I-XWJ)VM_{th}$ 与原存储切向架的 Frobenius 距离至多 $1/4000$。原 $21\times4$ 切向校正、$36\times4$ 预测框架与 $30\times4$ 真实残差的区间核验共同给出 $\|JU_0\|_F\le69/500000$；再用 $U_e-U_0=-XWJU_0$、$\|W\|_2\le8/5$、$\|X\|_2\le1+10^{-10}$ 和 $\|U_0-U_{stored}\|_F\le2^{-28}$ 完成估计。此结论适用于刚性解所处的整个侧变量盒。2026-12-01 在 Lean 4.35.0 单核、4 GiB 限额内按文件作用域联编，427.66 秒、3,990,324 KiB。总输入 SHA256 `4739f08b0e4755bbd30308c678141b659366683290a98eda63c0e1e596cd9064`，数据模块 `7b2b9236c84aa6a18663bd3717ee0732d0d972c4f8c32d8aafea4228e7dad971`，全部严格检查的声明只依赖三项标准公理。[真实切向架](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstTangent.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PhysicalTangentRegression.lean) · [原源数值转换](../experiments/export_first_tangent.py)

### 将真实正规左逆和定点系数矩阵比较

令 $A=JX$，$B$ 由第 0 个中心的 36 个复数矩形中点形成，再令 $V=(B^TB)^{-1}B^T$。矩形和冻结列的有理运算给出 $\|A-B\|_F\le 301/10^6$，而且中点 $B$ 本身也落在已验的 $1/256$ Jacobian 矩形中。独立生成 $21\times30$ 个分母为 $2^{32}$ 的候选定点数 $W_0$，然后用有理数验证其正规方程残差 $\|B^T-(B^TB)W_0\|_F\le15/10^9$。

取 $E=A-B$, $P=I-BV$, $W=(A^TA)^{-1}A^T$，则 $B^TP=0$，$WA=VB=I$，并有
$$W-V=-WEV+(A^TA)^{-1}E^TP.$$
由于 $P$ 是正交投影，且 $\|(A^TA)^{-1}\|=\|WW^T\|\le(8/5)^2$，相同的界也适用于 $B$。于是 $\|W-W_0\|_F\le(8/5)^2(2\cdot 301/10^6+15/10^9)<31/20000$。原 Jacobian 盒中有理数的验证和 630 项候选值可以由标准 Python 独立重算。本轮保存的是上述定点证书及扰动推导；谱扰动定理及这份新误差的单一 Lean 消费者尚待验证。[检验器](../experiments/check_first_canonical_inverse_error.py) · [可重放定点证书](../notes/seed0-canonical-left-proposal.json.gz)

### 首种子完整预测器的一组可复算保守常数

设 $U_0,H_{2,0},W_0$ 为本页固定的有理近似。从 $H$ 的 36 个矩形中点组成 $z^0_{il,k}=H^0_{ik}\overline{H^0_{lk}}$。有理数检验逐项给出真实复数权重误差小于 $1/20000$。对混合二阶 $D^2F(U_0,X)$ 与三阶预测导数 $D^3F(U_0,U_0,U_0)+\sum_{\rm sym}D^2F(H_{2,0},U_0)$ 只需两个定点表。原始两表的 Frobenius 范数至多 $6.41,6.39$，左乘固定 $W_0$ 后至多 $2.872,4.193$。利用 $\|W-W_0\|_F\le 0.00155$、$\|U_e-U_0\|_F\le 1/4000$、$\|H_2-H_{2,0}\|_F\le0.006$ 进行多线性误差传播，得到 $c<2.891$、$t_3<4.445$。[两个定点张量的完整重算](../experiments/check_first_predictor_envelope.py) · [精确残余及有理标量](../notes/seed0-full-predictor-arithmetic.json)

其余高阶量采用它们在任意单位方向组上的界。对相位方向 $v_j$，固定行对的能量为 $e_p(v_j)=\sum_k|v_{ik}-v_{lk}|^2$。对最初两个因子应用 Cauchy–Schwarz，并对其余因子应用 $|v_{ik}-v_{lk}|\le\sqrt{e_p(v)}$，得到每个加权相位乘积和模方至多 $\|z\|_\infty^2\prod_j e_p(v_j)$。又有 $\sum_p e_p(v)\le6\|v\|_F^2$ 和 $e_p(v)\le2\|v\|_F^2$，故 $m$ 阶方向导数对单位输入的范数至多 $\|z\|_\infty\sqrt{6\cdot2^{m-1}}$。乘上任意真实相位增量保留权重的模，因此 $\|z\|_\infty\le1.001$ 时，二至五阶可统一取 $7/2,5,7,10$。

对 $p(t)=tU_e+\tfrac12 t^2H_2$，记 $u=1.000251,\beta=1.319,x=1+10^{-10},s=u+r\beta$。在 $|t|\le r$ 时 $\|p'\|\le s$、$\|p''\|\le\beta$。以 $K_2,\ldots,K_5$ 表示上段二至五阶系数，则 $d\le(8/5)K_2x^2$，$a_2\le(8/5)x(K_3u^2+K_2\beta)$，$L_{3a}\le(8/5)x(K_4s^3+3K_3s\beta)$。沿预测曲线反复求导给出 $t_4\le(8/5)(K_4u^4+6K_3u^2\beta+3K_2\beta^2)$ 和 $L_5\le(8/5)(K_5s^5+10K_4\beta s^3+15K_3\beta^2s)$。这些是作用在方向上的上界；使用它们时只需泰勒公式沿原径向参数和正规测试方向求值。

在原发布半径和预算上取 $\tau=0.0024$, $\mathrm{gap}_P=1/7500$, $\mathrm{gap}_U=1/4000$。将 $c,d,a_2,L_{3a},t_3,t_4,L_5$ 依次向上取整为 $3,6,16,55,4.5,110,500$。所得收缩率为 $0.405636813$，原点残差至多 $0.001250001$，严格自映射余量大于 $0.00017647$，存储相位误差至多 $0.009153334$，发表预算为 $0.009646268$。精确有理输出 SHA256 为 `a46a8e8f2ae792d34136ae9dc00d715cc03325d757049129b0bdb839cc025f49`。这些数值与推导还需要同所选中心的二阶残差、规范左逆扰动、三至五阶链式法则和 Banach 方程组成单个 Lean 消费者。最后从中心匹配解析芽延拓到完整闭椭球也仍需接入。此记录不改变完整 hC1 实例数。

### 真实中心相位误差缩小到 $1/7500$

第零种子原有的 76 个双倍角轨迹保存了 $2^{-84}$ 定点的末项。逐项核验第一行所涉及的实际角度后，起始余量可取 $2^{-61}$；连续十六次已验证的双倍角传播放大到 $2^{-29}$。与原 36 个复数矩形合并后，真实 $H_{ij}$ 到各自去相位参考指数的复距离至多 $1/130000$。取同一分支的相角再作双中心化，得到真实相角矩阵距离存储中心的 Frobenius 范数至多 $1/7500$。这提供了上一段完整预算中所用的 $\mathrm{gap}_P$。[细端点误差与真实相角](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSharpCenterGauge.lean)

对左右闭盒的任意实际 $H$，逐个复数的模也可直接从矩形及原相位逼近控制。由 $\|H_{ij}\|\le1+1/8192$ 得到每项 $\|H_{ik}\overline{H_{lk}}\|\le1001/1000$。在这个盒的全部 15 个行对上，真实二阶 Gram 张量满足 $\|D^2F[u,v]\|\le(7/2)\|u\|_F\|v\|_F$；这里无需把每个迫定元素的模先定为 1。[真实物理权重的二阶界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasHessianWeights.lean)

2026-12-02 上海时间，Lean 4.35.0 的分源作用域严格核验在单核、4 GiB 限额通过，墙钟 432.07 秒，峰值 RSS 3,367,084 KiB。两组消费者都只列标准三公理，输入 SHA256 为 `b246f439400dc556fdc9b12ad422db3d3f1d35a48113155828d982eea8d6d9df`。[相位消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SharpCenterGaugeRegression.lean) · [二阶消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PhysicalHessianWeightsRegression.lean)

### 任意阶加权方向张量与新的完整标量判据

对任意真实相位方向 $v_1,\ldots,v_m$、任意复权重 $z$ 及 $m\ge 2$，Lean 核已证明加权行差乘积和的输出模方之和至多 $6\cdot2^{m-1}\|z\|_\infty^2\prod_j\|v_j\|_F^2$。方向列表可以取任何长度，覆盖上文二至五阶估计所用的全部乘积。对完整七项保守系数的独立有理判据也通过内核。第一条界是一般多线性表达式的证书；将对应表达式识别为真实 Banach 方程的各阶导数和 Taylor 余项，尚待组合。[任意阶张量](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasHigherVariation.lean) · [首种完整标量判据](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstPredictorScalars.lean)

2026-12-02 上海时间，Lean 4.35.0 单核、4 GiB 限额下按各源作用域联编 170.99 秒，峰值 RSS 1,366,144 KiB，严格检查均只列三项标准公理。总输入 SHA256 `c6108b1d032ea323c7fac4b14d39ec681c892b57f2d09c46b1e71a75cbe68706`。[一般张量消费者](../../../verification/QatlibOpenQuestionsTests/MUB6HigherGramVariationRegression.lean) · [标量消费者](../../../verification/QatlibOpenQuestionsTests/MUB6FirstPredictorScalarsRegression.lean)

### 规范逆扰动的 Lean 定理

Lean 现已证明上述 $W-V$ 矩阵恒等式和实算子范数的误差传递。任意位于原 Jacobian 参考盒内的 $A,B$，若 $\|A-B\|_2\le301/10^6$ 且定点矩阵 $W_0$ 满足 $\|B^T-(B^TB)W_0\|_2\le15/10^9$，则 $\|(A^TA)^{-1}A^T-W_0\|_2\le31/20000$。证明给出正交投影与剩余投影对向量均不扩张，并用 $(A^TA)^{-1}=WW^T$ 控制逆 Gram。这里尚需把外部的真实矩形两项算术界绑定到此定理。2026-12-02 上海时间，Lean 4.35.0 共享池单核、4 GiB 限额按各源作用域联编通过，153.77 秒、3,449,904 KiB，严格公理白名单通过，SHA256 `32a8a0e372185c8c8392ed1a3edb1715cb03cd760b2d8e72b89d1d943f186999`。[扰动定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasInversePerturbation.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6InversePerturbationRegression.lean)

### 二次预测曲线上的一至五阶真实导数

对每一对行和六个复权重 $z_k$，直接微分 $\sum_k z_k\exp(i(a_kt+b_kt^2/2))$。Lean 在任意实数 $t$ 判定了连续五次的真实导数关系。瞬时速度记为 $s=a+bt$，则各阶除去公共指数的多项式系数依次为 $1,is, ib-s^2,-3bs-is^3,s^4-3b^2-6ibs^2,10bs^3+is^5-15ib^2s$。这给出上文三阶张量中三项二次–一次混合项、四阶的 $6,3$ 和五阶的 $10,15$ 系数来源。2026-12-02 上海时间，Lean 4.35.0 单核、4 GiB 限额下按独立作用域联编 55.86 秒、1,312,248 KiB，严格三公理白名单。核输入 SHA256 `46e30f90c862727db2b68ee86ae527942378a5ee6d8e8c0a7292ccb62ef5a023`。[复数曲线及六项真实导数](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPredictorJets.lean) · [五阶消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PredictorJetsRegression.lean)

### 真实中心左逆候选的完整整数资料

对实际中心矩形、共同冻结基及 630 个候选逆权重，Lean 把 630 个 Jacobian 中点和 630 个半径逐项重新展开为六个原行差项的乘积和，核对全部 441 个 Gram 整数和与参考盒的关系。半径平方和和正规方程残差平方和均在统一整数分母下直接规约，给出先前所用的两条 Frobenius 算术界 $301/10^6$、$15/10^9$。从这些整数逐项提升到真实矩形内任意 $H$ 的连续算子误差仍有一个几何消费者。2026-12-02 上海时间，Lean 4.35.0 在单核、4 GiB 限额下按文件作用域联编通过，248.01 秒、3,149,120 KiB，全部来源绑定及两条平方和只依赖三项标准公理。数值模块 SHA256 `f8e625c137890202a62925bcb7d61dadb695571f02e4dad23d8bb3367fb48179`，联编输入 `95b89a46d10c76eafa6ff443aa8ebb1d72edf561ae7f977c6583ed0b133cf67f`。[整数数据模块](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasInverseProposalData.lean) · [标准 Python 导出](../experiments/export_first_inverse_proposal.py) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6InverseProposalIntegersRegression.lean)

### 真实正规方程的候选图在完整闭参数球上连续

把发布的四个参数、21 个法向未知量分别置于欧氏空间。联合正规方程逐项计算 15 组加权复相位和，相位为切向一次项、二次预测项一半、以及正规线性项之和；再按原顺序取 15 个实部与 15 个虚部并左乘 $W$。Lean 已证明该联合映射处处实解析。在原保守半径上，只要真实联合映射满足校准的统一正规导数界和原点残差界，严格自映射余量就把每个闭盒中的投影零点放入开盒。正规偏导与恒等算子的距离小于 1，因而可逆。隐函数定理在每个点产生局部解析解，来源闭盒里的唯一性使这些解给出同一个选择函数。这个函数在整个闭参数球连续，在开球实解析，并在每一点满足真实正规方程。此定理将正常方程参数化的解析性与粘合从数值待验条件中消去。实际 $W,U,H_2$ 的统一导数界和原点 Taylor 残差仍需交给该消费者。[严格开盒与解析图](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasAnalyticGraph.lean) · [实际联合正规方程](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalNormalMap.lean)

2026-12-02 上海时间，Lean 4.35.0 以共享池单核、4 GiB 限额按文件作用域联编通过，含等待墙钟 318.97 秒，峰值 RSS 1,440,884 KiB。最后声明 `PhysicalNormalMap.calibrated_graph` 及全部消费者只列三项标准公理，总输入 SHA256 为 `f6ef99932058e9b610f9475f9e9fc9d6e2cbc9f62ed3c8904fcbd77b5fae1b5c`。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6AnalyticProjectedGraphRegression.lean)

### 正规方程原点残差的完整 Taylor 系数

对任意 15 组复相位和及 $21\times30$ 实矩阵 $W$，Lean 将 15 个实部和 15 个虚部按发布顺序打包，以 $W$ 投影到真正的 21 维欧氏空间，并证明其范数平方就是 21 项实坐标平方和。任意实参数处，前一阶投影曲线的导数均等于后一阶投影曲线。若中心零、一、二阶投影为零，三、四阶中心范数受 $t_3,t_4$ 控制且整个参数线段上的五阶范数不超过 $L_5$，则在 $0\le t\le r$ 上，真实向量的范数至多 $t_3t^3/6+t_4t^4/24+L_5t^5/120$。证明依次积分五个有导数的向量范数界，保留了因子 $5!$。这将预算表中的原点残差接到真实相位与 $W$ 投影曲线，仍须对源 $(U_e,H_2)$ 的具体张量应用现有界。[Banach 值余项](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPredictorRemainder.lean) · [真实投影曲线](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasProjectedPredictor.lean)

2026-12-02 上海时间，Lean 4.35.0 单核、4 GiB 限额联编 136.13 秒，峰值 RSS 1,412,852 KiB，具名投影余项和各级消费者均仅列三项标准公理。联编输入 SHA256 `27d8c9c80287258316666fda67fa7174f7d971b77269db9ec6eebfa2d8185b49`。[五阶余项消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PredictorRemainderRegression.lean) · [实际投影消费者](../../../verification/QatlibOpenQuestionsTests/MUB6ProjectedPredictorRegression.lean)

### 从四个种子坐标和真实复 Gram 矩阵识别物理解

Lean 已逐一对上来源中的 15 对行和每对的实、虚部。去掉首列相位相当于给行重叠乘以一个非零复数。因此，对任意实相位矩阵，源文件的 30 个输出同时为零当且仅当 $HH^*=6I$。任意在开球内解析、连续到闭球边界的相位图，若在中心邻域确实给出 Hadamard 矩阵，则在整个闭球上都给出 Hadamard 矩阵。这一推导也包含边界，矩阵的 36 个元素全为单位模。[30 个输出与整球 Gram 恒等式](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasGramContinuation.lean)

对已居中且固定四个种子坐标的任意实相位差，取其余 21 个去相位坐标，再乘发布的冻结矩阵的逆，恰好得到唯一的 21 个正规方向系数。对与预测曲面同中心的连续解支，这些系数在中心附近进入欧氏正规球。因此，当独立的物理解在同一管内满足投影方程且投影零点唯一时，它与预测曲面加所选正规修正逐点相等。另已证明将实际二次相位图的中心、切向、曲率及正规方向全部按同一个行差取相位后，任何真实 Hadamard 解都会成为上述 21 维方程的零点。[冻结坐标与中心芽识别](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalCoordinates.lean) · [物理 Gram 到投影方程](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasProjectedGram.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PhysicalGermRegression.lean)

2026-12-02 上海时间，Lean 4.35.0 在共享池按上述源码自身的定义与作用域分别检查实际 Gram 延拓、21 个冻结方向与实际投影三项。墙钟分别为 203.24、72.28、89.76 秒，峰值 RSS 分别为 1,387,296、2,051,948、1,433,044 KiB，退出码均为 0。三项均启用 warnings-as-errors 和传递公理检查。应用到种子 0 仍须给出满足两组数值界的实际系数，并识别来自双侧解的同中心物理相位芽。

### 同一 4.35 内核的实际侧签名平方恒等式

在 OQ 当前工具链重放上游 `Step2/SideAlg.lean` 的侧行代数、`lam_eq` 和 `PRM/SideRoot.lean` 的完整签名二次方程证明。对两个实际三元单位行 $x,y$，若 $h_S(x,y)\ne0$，则 $R_S(s_S(x),s_S(y),r_S(x,y))=4\Im(T_S(x,y))^2$。此次保留原证明、原 MIT 许可与独立命名空间。上游两份源文件 SHA256 分别为 `7222a528d2ef4c2a62e7074e4a245c54b9c9e9085ce716f934cf72e2fe25c197`、`af04d05a2bc711aaa50583c8bf506d3da76e757c6cd7d3ba6bb03962345c91d1`。2026-12-02 上海时间，按各源作用域严格联编 60.47 秒，1,307,224 KiB，三公理白名单，输入 `b4b49bd663866b6fb1ab190a45a0f99878dec15156b983a6a35d414a755f8c72`。[4.35 原理证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPublishedSideRoot.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6PublishedSideRootRegression.lean)

在种子 0 的原校准半径上，`MatchedChart.calibrated_physical_chart` 现在将上述结果合成到单个闭球物理定理。给定论文实际型的 $W,U,H_2$、投影导数界与原点残差界，以及一支在中心邻域具有正确四个种子坐标与 Gram 矩阵的连续相位提升，内核推出存在同一支 21 维正规修正。此修正连续到闭球边界、在开球内解析，所得完整 $6\times6$ 复矩阵在原闭球每一点都满足单位模与 $HH^*=6I$。消除来源数值界和局部物理相位的假设，仍是给出本球实际 C1 实例的必要步骤。4.35 严格联合重放使用源码输入 SHA-256 `7900efb245c467a578c392e2448da1958ed24c7d6808f29b8ed64bcca7551800`，墙钟 127.34 秒、峰值 2,141,036 KiB，退出码 0，传递公理为 `propext`、`Classical.choice`、`Quot.sound`。[整球物理图的定理与全部前提](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasMatchedChart.lean)

### 转置种子保留判别量 $R$

在同一个 Lean 4.35.0 内核中，把原四个单位复相位 $a,b,c,d$ 的横侧 Gram 数据和纵侧 Gram 数据对应起来。以 $D=abcd$ 清除各相位共轭产生的分母后，三个多项式 $Dg,D\eta,D^3\chi$ 全部在交换 $b,c$ 下不变。因 $D\ne0$，得 $g,\eta,\chi$ 并由此得 $R$ 在转置下相等。已验的原水平 $R$ 与发布侧行判别式 $R_S$ 的正规化也在同一文件中证明，因此竖侧可以直接复用原有全半径 $R>19$。[全部相位的转置恒等式](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTransposeDiscriminant.lean)

2026-12-02 上海时间，按各源作用域的严格消费者在单核、4 GiB 限额下通过，耗时 78.61 秒，峰值 RSS 1,595,008 KiB，依赖三项标准公理。联编源码 SHA256 为 `b9a2908e865233f3d4069444234eb9ab3ba79187cc3faca437cd34ee41e3b460`。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6TransposeDiscriminantRegression.lean)

### 局部复 Hadamard 矩阵的连续实相位提升

给定同一中心上的实相位代表，Lean 用各个复矩阵元素与中心相位之比的主辐角在中心附近作连续提升。逐行逐列居中保持全部 30 个 Gram 零条件。四个去相位种子坐标可由四个矩阵元素的乘积及其共轭直接读取。若预测与独立复矩阵的这四个复数在中心附近一致，两者选定的实相位在中心相同，则各差在中心附近作为实数也等于零。这给出整球定理需要的连续、居中、保种子坐标的相位差与真实 Gram 初始条件。4.35 共享池按实际源码联编，含等待 80.21 秒、峰值 2,121,304 KiB、退出码 0，输入 SHA-256 `f47c99878c689aa1e0d2840a0984329e9fe1d6311c418cb0ccd7536142a3bef9`；传递公理审计通过。[从单位模矩阵构造局部实相位](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasContinuousPhaseLift.lean)

### 整球相位预算与实际 36 个相位的距离

在发布的 36 个实相位上使用欧氏范数，把冻结的 $36\times21$ 正规矩阵速度界直接作用于所选正规根。Lean 已证明，对任意落入原正规管的根，只要实际二次项满足 $\|H_2[p,p]\|\le\beta r^2$ 且真实中心和切架与存储值满足前述误差，二次相位图与原存储仿射预测的距离严格小于原预算 $n$。证明以具体冻结矩阵推出 $\|Xz\|\le(1+10^{-10})\|z\|$，保留二次项系数 $1/2$，可直接和同一个整球物理图逐点合成。此处采用全零整数绕数即可。联合源码输入 SHA-256 为 `8517ae10f92542d836463da9c2e0213e10fadc7451c151383edc406a2a37c632`；4.35 共享池单核严格重放 135.64 秒、峰值 2,298,860 KiB、退出码 0，仅三项标准公理。[实际冻结矩阵与存储相位距离](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasMatchedPhaseError.lean)

对实际的上左块 $E(\theta)$，Lean 直接从完整六阶分块矩阵的四个乘积读出 $e^{i\theta_j}$，且该等式对任意另三块成立。将这四个值与连续实相位提升和整球物理定理合成，可直接从真实分块矩阵的中心芽进入闭球结论。应用到原证书仍须核实真正的数值估计、底块单位模及此参数化的源数据。共享池 4.35 严格联合重放 100.07 秒、峰值 2,145,800 KiB、退出码 0，仅三公理。输入 SHA-256 为 `b522daef5ac1697a7361b97777646c3addacbf2b367f26518f16c8d4379e2a55`。[原四块与同一整球物理图](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasJoinedSeedGerm.lean)

### 源数据参数化下的整球物理图与同一相位包络

实际切向列取 $V M_\theta+X Z_1$，二次列取 $X Z_2$。冻结正规矩阵的四个种子坐标全为零，$V$ 在这四个坐标上为恒等矩阵。Lean 对任意实参数及任意正规修正，证明该相位图的四个去相位坐标恰是中心加 $M_\theta w$，且居中性保持。将这条恒等式代入真实分块矩阵和距离界，得到同一正规根在原闭球上同时满足 36 项单位模、真实正交 Gram、四个源种子相位与严格的原存储框架误差。定理完整列出两组正规方程界、中心附近实际完成块的条件和二次项与存储误差界；要交付原球的 `RepO` 和 `hC1`，还须核实这些输入及整球定向。

4.35 单核 4 GiB 限额从源重放 236.66 秒、峰值 2,322,476 KiB、退出码 0，联合源码 SHA-256 为 `7d0c55ec6d0eef2f49fd8b39015dbd321b9c5c5469313c4d99035fbafa80fb33`。完整消费者传递公理仅三项标准公理。[四相位保持与真实冻结框架](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceChartCoordinates.lean) · [同一相位图上的闭球结论与全部假设](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceEnclosure.lean)

### 原第 0 个完整闭椭球上两种签名的方向

Lean 已把原始 256 个区间格的 $R>19$ 证明、四个实际相位的转置不变性、发布的 $R_S=4(\Im T_S)^2$ 和原中心左右侧管放在同一条严格证明中。对全参数球内连续、逐点解原六个实方程的两支侧行，判别式严格为正首先排除 $g=0$，再由 $|h_S|^2=g$ 排除侧矩阵奇异。横竖两侧的 $|\Im T_S|$ 均大于 2。闭欧氏参数球连通，连续实值签名不能从原中心的符号越过零。对上游实际按列置换的 permanent 与共轭乘积构成的 $\psi$，结论是全半径 $\Im\psi(B)>2$ 且 $\Im\psi(C)<-2$。这里 $C$ 是来源中的转置下侧块。要求的连续两支、原方程和起点位于两个原闭管均列在定理中。构造完整匹配分支仍属原 hC1 的独立义务。[平方恒等与连通延拓](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSignatureContinuation.lean) · [实际完整椭球消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedZeroOrientation.lean)

2026-12-02 上海时间，Lean 4.35.0 将相同源 $R$ 的全数值格、实际源双侧中心管及上述连续结论按各文件作用域在同次执行内从源核验通过，558.24 秒、3,182,864 KiB，单核和 4 GiB。最终声明 `SignatureContinuation.full_seed0_published_signs` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。完整联编输入 SHA256 为 `04db6b928d53adf79fc8e9acb4595d1f2c2ab24370cff0cc22443f83ac49ee05`。[严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedZeroFullSignsRegression.lean)

二次列的 16 个参数方向严格按来源次序 $4i+j$ 展平。真实输入 $p\otimes p$ 的欧氏范数恰为 $\|p\|_2^2$。任意 $21\times16$ 源矩阵的欧氏算子谱界，乘以实际 $36\times21$ 冻结矩阵核过的谱界，就能代入物理二次相位项。4.35 严格联合源码输入 SHA-256 为 `cc29031c663f32c2a68b82878320a2fad6192d3f0974dfce747fd46005f30b0b`，核验 294.78 秒，峰值 2,306,308 KiB，退出码 0，仅三项标准公理。[物理二次项与真实矩阵谱界的对应](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasHessianTensorTransport.lean)

同一整球相位图的中心修正已证明恰为零。中心处真实完成矩阵的 Gram 和图的 Gram 分别给出同一正规方程的零点，且二者位于同一收缩唯一性球内，因此 $f(0)=0$，该图在中心等于给定真实相位的水平投影。`calibrated_enclosure_anchored` 的其他条件与原入口相同。4.35 联合重放实际退出 0，含等待 545.86 秒，峰值 2,318,216 KiB，严格公理白名单通过，输入 SHA-256 `0012e6afdae67ad1c28955f0cedec635dbe11eb5cd16bc6665b043f9f1bdb915`。[中心唯一性及精确锚定](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceEnclosure.lean)

### 有理近逆与实际冻结方向

取发布中心和 36×21 冻结方向得到 30×21 区间雅可比。以 $A_0$ 表示 630 个有理中点，以 $W_0$ 表示 21×30 个有理近逆条目。Lean 从逐项整数关系推出 $G_0=A_0^{\mathsf T}A_0$，证明区间半径矩阵的 Frobenius 范数至多 $301/10^6$，以及 $\|A_0^{\mathsf T}-G_0W_0\|_F\le15/10^9$。这里的实中心雅可比还要用各个三角函数包含与扰动定理，才能推出真实左逆与 $W_0$ 的距离界。[有理几何和区间来源](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasInverseProposalGeometry.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6InverseProposalGeometryRegression.lean)

2026-12-02 上海时间，固定提交 `f41e7b6f8e` 的源作用域与严格消费者以 OQ 4.35.0 联编通过，三项标准公理，455.68 秒，峰值 RSS 3,453,924 KiB。联编源码 SHA256 为 `e26d6bd757865130cc70cb425897b5c5e11e5cbb86887532c7e24c42f257b4fa`。

对原 0 号 Hessian 候选的 336 个坐标与全部 256 个 Gram 条目，Lean 证明 $Z_2$ 的欧氏算子范数至多 $1.3129$。作用于真实冻结矩阵后，在任意实方向上取得物理二次修正 $H_0=XZ_2$ 的界 $1.313\|p\|^2$。另有显式消费者将实际二次项与该候选之间 $0.005921950000592195\,\|p\|^2$ 的偏差界提升为原闭球所需的 $1.319r^2$；偏差界本身仍需从真实残差核准。4.35 严格联编所有具体谱数据、张量映射和相位结果，退出 0，325.10 秒，峰值 2,316,832 KiB，输入 SHA-256 `f9963dbcae450d0c10e286d7c7a965a6701e6a147f631757a47eca0ae6eb3061`，公理仅三项标准公理。[原 21×16 定量谱证书](../experiments/first-hessian/README.md) · [真实 36 维物理二次候选及偏差消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianPhase.lean)

### 同一闭球物理图的两个源签名

设 $Q$ 是六阶实相位，$H_{ij}=\exp(iQ_{ij})$。取 $D_{ij}=Q_{ij}-Q_{i0}-Q_{0j}+Q_{00}$，则 $\exp(iD)$ 第一行与第一列均为 1，并有显式行、列单位相位把它还原为 $H$。从 $HH^*=6I$ 取得前三行间的三个复正交关系，从 $H^*H=6I$ 取得前三列间的三个复正交关系。四个种子相位只需通过指数匹配。这六个复关系分别给出发布的横、竖各六个实方程。[六阶矩阵与实际双侧方程](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasObservedSides.lean)

对原索引 0 的 $\theta_0$、$M_{\rm th}$ 和完整公布半径，闭球校准图在中心回到真实配对根。两侧的中心矩阵正是原 $B,C$，对实角的整数绕数没有附加限制。判别式连续性使同一校准图上的 $\operatorname{Im}\Psi(B)>2$ 且 $\operatorname{Im}\Psi(C)<-2$。定理同时保留整球 Gram、四个种子相位和相对原 $P,U$ 的 Frobenius 误差，并给出原型整数矩阵 $N=0$。它仍以实际投影的整管雅可比界、半径上残差界、局部物理解芽以及输入帧界为前提。[中心锚定](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasAnchoredSignatures.lean) · [原参数闭球和符号](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSignedEnclosure.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SignedEnclosureRegression.lean)

2026-12-02 上海时间，科学提交 `4eb49de6d5` 和主线 `9ee9a61587` 的 57 个源文件在 OQ 4.35.0 内核按各自作用域联编，严格消费者退出 0，只使用三项标准公理。联编输入 SHA256 为 `731341cb042d46d8e635efe1bffca3beb94c905ac6c9889ce57096a1d71109c9`，耗时 651.70 秒，峰值 RSS 3,412,776 KiB。

对两组原中心管中的任意横竖根，真实切架 $U_e$ 到二次证书所用候选 $U_0$ 的 Frobenius 距离已核到 $221/10^6$；原存储仿射架的 $1/4000$ 结论保留。$U_0$ 的同一组 144 个源分子还满足整体平方和界 $\|U_0\|_F\le2$，以及对任意四维实方向的 $\|U_0p\|_2\le1.000001\|p\|_2$。谱界由四阶分式消元的正主元与原整矩阵逐项核准。4.35 严格输入分别为 `9dfc6497014f2c46d27288b7d1dfa6c4fb48b6a4444daf44c9e76da93cd66bc8`（549.48 秒、3,954,364 KiB）及 `0583f31c766185b0577ab635badab3db01f3331f46b4139719ac810f669043df`（239.09 秒、1,182,712 KiB），实际退出 0，三公理白名单通过。[真实与候选切架之间的距离](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstTangent.lean) · [候选的两个矩阵范数](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstTangentSize.lean)

对 30 个实输出和 16 个二次方向，Lean 重算全部 480 个残差的区间中心及误差。每个行差项都使用实际的两个切向行差之积，加真实候选二次行差的一阶系数项。原 36×16 候选相位分子、共同分母及 480 个整数平方的总和也由内核检查。对满足这些逐项区间的任意实矩阵，Frobenius 范数至多 $201/10^6$。正在把物理中心矩阵的各个复数条目接到此界。导出器曾缺少包围两个整项的求和括号，裸源检查定位并修正后重新从原基文件生成，数值表未变。4.35 重放退出 0、425.50 秒、3,170,012 KiB，联合输入 SHA-256 `9a1f33e71edf8e8c93b0416b80a8687f5746f5c6ed6938464317a05f42491435`，五项最终消费者均通过公理白名单。[480 项整数证书](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasQuadraticResidualData.lean) · [严格实数范数界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasQuadraticResidualNorm.lean) · [原始输入导出](../experiments/export_first_quadratic_residual.py)

残差表采用的 336 个正规分子与给出谱界的 $Z_2$ 在 Lean 中逐项相等。全部 $36\times16$ 个 `hNum/uDen` 确实是同一个物理候选 $XZ_2$ 的坐标。对四个实参数的任意方向 $p$，满足源 480 个逐项区间的残差矩阵作用于 $p\otimes p$ 时，真实 30 维向量范数至多 $(201/10^6)\|p\|^2$。两项核验均退出 0、通过三公理白名单；输入 SHA-256 分别为 `51e25787663c80a69a9ac1fe6115a8217f29c323aa10efcc0a2571f2deae5ecc`（450.47 秒、2,102,424 KiB）与 `e935c57d192ac3e03be62fefe5b9258fad16b3f4c25aa4126b692724d04adbb3`（818.58 秒、3,248,636 KiB）。[残差与谱界采用的同一个相位张量](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasQuadraticProposalAlignment.lean) · [原始区间矩阵在四参数每个方向的作用](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasQuadraticResidualAction.lean)

对原 `wholeball.py` 的直接行差，已独立证明 $\sum_k z_{ak}e^{i(A_{ik}-A_{lk})}$ 等于完整物理 Gram 项乘以仅依赖中心的单位相位。冻结中心第一列为 1 时，$z$ 恰为原矩阵两行对应元素及其共轭之积。这个等式对所有参数和所有正规方向成立；可对直接扰动使用原区间和 $W$。另一种以首列为参考的投影保留自己的数值假设。4.35 逐源与严格公理检查退出 0，102.59 秒、1,444,476 KiB，输入 SHA-256 `d8a19da05ef60949089f9114f1511ff2d93295fbcb471df487a8846ef6568066`。[原始行差的 Gram 公式与冻结中心权重](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPublishedProjection.lean)

### 发布数值所用的行差

发布程序在行对 $(i,l)$ 上取 $d(A)_{ilk}=A_{ik}-A_{lk}$，据此计算 $J,U_e,H_2$ 及混合导数。原固定中心 $P$ 的系数为 $z_{ilk}=\exp(i(P_{ik}-P_{i0}-P_{lk}+P_{l0}))$。因此发布的扰动行与六阶物理 Gram 有精确关系

$$
\sum_k z_{ilk}\exp(i d(A)_{ilk})=
\exp(i(P_{l0}-P_{i0}))\,\mathrm{Gram}(P+A)_{il}.
$$

OQ 原 `ProjectedGram.slopes` 对扰动使用 $d(A)_{ilk}-A_{i0}+A_{l0}$，相较上式多一个随 $A$ 改变的单位复因子。两种行函数在完整 Gram 为零时同时消失。给定 21×30 固定投影矩阵 $W$ 后，还需把发布的全管雅可比及中心残差接到使用 $d(A)$ 的实际投影。已验的 `ObservedSides.signed_enclosure` 保留其声明中的归一化投影假设。[固定上游的行差与雅可比](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py#L185-L195) · [OQ 既有相位函数](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasProjectedGram.lean)

对原 0 号两中心管、任意四维实方向 $p$，真实切架还满足 $\|U_e p\|_2\le1.000222\|p\|_2$。这直接来自上述 221 ppm 的真实误差及同一候选的 1.000001 谱界，小于校准的 1.000251。4.35 严格联编通过，输入 SHA-256 `591df36a52561522c974bc9f0ce37269452cecec6cb69f6d36525df12aca7077`，含等待 1,031.96 秒、峰值 3,960,624 KiB。[真实切架的每方向估计](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrueTangentSize.lean)

整球以同一投影约定同时消费正规雅可比、预测残差和真正中心的 Gram。旧的首列参照接口以及新的 `SourceEnclosure.published_enclosure_anchored` 各自从头通过 4.35 源核验。后者选择发布程序的直接行差，整个闭球上的物理 Gram、四个相位、存储误差、连续性、解析性及零中心修正取同一个 $f$。联合输入 SHA-256 `a23511e2f5e51a96d7881f24fc2acf2f0a8c2dd08ed73794face1d4ef7b5d85c`，152.67 秒、2,325,784 KiB、退出码 0，两个约定的端点均只列三项标准公理。[按投影约定参数化的正式端点](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceEnclosure.lean)

在原 0 号两中心管内，把 15 个实际复二阶行重叠按原顺序投影为 30 个实输出。Lean 证明双线性位移差的界为 $(7/2)\|A-B\|_F(\|A\|_F+\|B\|_F)$。代入切架误差 $\|A-B\|_F\le r/4000$ 与候选 $\|B\|_F\le2r$，得到真实 Hessian 残差预算的变分项 $(7/2)(1/4000)(4+1/4000)r^2$。严格 4.35 核验退出 0，259.31 秒、3,367,384 KiB，输入 SHA-256 `a3966cb95a1ee0f917b86b4187dfc9b1c2a67f17deac1d3ea3a6ce25163fc311`。[实际二阶行差和中心处的双线性误差](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalHessianVariation.lean)

### 真实中心上的 480 个二阶残差

对首个种子的两侧 Krawczyk 管中任意 $h,v$，取原四块的 $H=\mathrm{actualH}(h,v)$，原切架候选 $U_0$ 和原 21×16 个法向系数产生的物理二阶帧 $H_0$。对于原三十个实行和十六个有序参数对，残差逐项为对六列求和的 $D^2F(H)[U_0,U_0]+J(H)H_0$。从真实 $H_{ik}\overline{H_{lk}}$ 取数，二阶权重分别为实部取负与虚部取负，一阶权重分别为虚部取负与实部。每一项的绝对值均被其源整数上界 `absNum i j / scale` 包住，480 项平方和不超过 $(201/10^6)^2$。[真实矩阵权重和区间和](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalQuadraticResidual.lean) · [已对齐两组相位帧的逐项结论](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasQuadraticResidualFrames.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6QuadraticResidualFramesRegression.lean)

首个严格回读仅使用三项标准公理，530.22 秒，峰值 RSS 3,609,672 KiB，联编输入 SHA256 为 `8e4b6a1b055320692fd74e72ef1a693d2fc21eed4988fa99d6e3aa1e4e018e04`。提交 `ec485c04b6` 将一处行末空格移除。

真实中心的法向修正取同一个左逆 $W$ 和同一个原法架 $X$。在两根的已证管内，Lean 给出每个四维方向上的误差界
$\|{-XW\,D^2G[U_e p,U_e p]}-XZ_2^0(p\otimes p)\|_2\le0.005921950000592195\,\|p\|^2$，假设同一候选的真实行残差不超过 $201\times10^{-6}\|p\|^2$。另一个严格检查把张量的源顺序 $4i+j$ 和双线性作用逐项等同。误差定理的 4.35 严格检查退出 0，用时 561.30 秒、峰值 3,977,020 KiB，输入 SHA-256 为 `78ccb21ffc70b285f28a7e8effc734cf800666f4d4e6154a1847fc36f2d266c2`；张量恒等式检查用时 72.42 秒、峰值 1,338,900 KiB，两项均只用了三条标准公理。[真实向量误差](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrueQuadraticAction.lean) · [原顺序上的双线性作用](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPackedHessianTensor.lean)

### 原图零的真实二阶法向项

对第一组有理中心管中的每一对真实中心参数，`FirstHessian.true_source_hessian` 证明了原球上每个 $p$ 都满足 $\|XZ_2[p,p]\|_F\le1.319\,r^2$。这里 $Z_2=-W\,D^2G[U_e,U_e]$、$W$ 为该中心真实法向雅可比的左逆、$U_e$ 为同一中心的真实切架。证明将这一张量与发布的候选作比较，把真实中心的全部 $30\times16$ 个行残差接到上述误差推导中。此项只需两个已经能分别构造根的中心管，以及原球内的 $p$。4.35 的源闭包及严格公理检查用了 711.63 秒、峰值 3,968,352 KiB，退出码 0，输入 SHA-256 为 `76bbc94ee7a681ddef7d99f9e84481b82062925a47b7ef052bba304324179b00`。同一图的整个投影雅可比与整球残差仍待验证。[真实二阶法向项及连续方向全称](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrueSourceQuadratic.lean)

同一组真实中心现在也直接确定源坐标中的一阶系数 $Z_1=-(WJV)M_\theta$。将 $VM_\theta+XZ_1$ 的每一列重排至发布的 $36\times4$ 顺序，Lean 得到原闭球每个 $p$ 的线性相位误差不超过 $r/4000$，可与同一图的二阶项合用。4.35 源检查退出 0，504.21 秒，峰值 4,017,688 KiB，输入 SHA-256 为 `3618d681b003eb7aa6b02d24c89be534e6b48b1eed1526b9b2ea4ce415392d0c`。[真实切架在原图上的每方向误差](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstSourceTangent.lean)

### 发布投影的真实中心系数

`published_signed_enclosure` 已针对发布程序的直接行差通过检查，在同一相位图上给出原先的全部物理结论与两个签名。它只接受直接投影对应的雅可比和残差条件。58 个源文件固定主线 `8e4e2f459a`，694.47 秒，峰值 RSS 3,355,088 KiB，联编输入 SHA256 为 `a7583815a790009afa3c43e8284ff6844d2ef0fbf0f0fed79336394314e62494`。[两种投影各自的严格端点](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSignedEnclosure.lean)

另一次内核检查同时验过实际中心矩阵第一列恒为 1，以及直接模型的冻结权重恰为 $H_{ik}\overline{H_{lk}}$。同一轮复验了规范化源码中的 480 个真实残差及其平方和；489.52 秒，峰值 RSS 3,590,468 KiB，三项标准公理，输入 SHA256 为 `2296ff17d5158d429d6c1ea046bce4e7bd756f8418853634c4b924033ba4f36c`。[真实冻结权重](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFrozenActualCenter.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6FrozenActualCenterRegression.lean)

### 第 0 个种子三阶投影的有理候选

取发布的中心矩阵、切架候选 $U_0$、二阶相位候选 $H_0$ 和左逆候选 $W_0$。按 $16i+4j+k$ 排列方向，保留全部 15 个复 Gram 行的实部和虚部，生成器以有理数算出 $21\times64$ 个三阶系数。Lean 从 1,344 个确切整数证明 $25\sum_{a,j}n_{aj}^2<441s^2$，故除以公分母 $s$ 后的候选 Frobenius 范数严格小于 $21/5$。4.35 原文件核验退出 0，用时 197.31 秒，峰值 1,875,668 KiB，源 SHA-256 为 `59d9d43a087ae42cd24195442dfee348a22b2c89e25cf9428dc4bd00e3fe87c0`。[Lean 整数平方和证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicData.lean) · [原序生成器](../experiments/check_first_cubic_jet.py) · [有理结果、来源指纹与尺度](../notes/seed0-cubic-predictor-proposal.json)

将上述候选传给真实三阶导数，还需证明 Lean 中的候选矩阵恰等于原始源乘积，并传递参数、中心权重和左逆的误差。对单位参数方向，若 $\|A\|,\|A_0\|\le1.001$、$\|B\|,\|B_0\|\le1.319$、$\|A-A_0\|\le1/4000$、$\|B-B_0\|\le0.006$，中心行权重误差至多 $1/40000$，且 $\|W-W_0\|\le31/20000$，则双线性、三线性差的三角估计给出修正小于 $0.143$。脚本重算该有理标量后得到总界小于 $4.343$，留在原校准的 $4.5$ 内。该项的物理身份和完整解析传递仍属当前研究义务。

对任意实 $64$ 维输入，Lean 又将同一份原始候选数据的平方和接到 Cauchy–Schwarz 不等式，得到 $\|C_0x\|_2\le(21/5)\|x\|_2$。4.35 严格联编退出 0，用时 604.94 秒，峰值 2,255,976 KiB，输入 SHA-256 为 `c2c415eca4391b10b45a1cf6e37e9564525afb3ece05b890b00bae84998d79a9`。[所有 64 维实输入的算子界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicOperator.lean)

在发布的直接行差方程上，`FirstActualEnclosure.signed_chart` 已把实际中心的规范左逆、真实切架、真实二阶张量、存储中心和存储切架放入同一张定向原球图。在两根落入指定中心管、存在物理局部连续拼块且实际法向投影满足两个统一界时，Lean 得到全原球 Gram、四个种子相位、两侧指定符号和原有 Frobenius 相位预算。该定理不再需要另给中心、线性或二阶项误差。4.35 严格源闭包退出 0，1,479.22 秒、峰值 4,046,152 KiB，输入 SHA-256 为 `6a3bde17f90f6d7ffee7ce2dbfa8d3e682d7424851f404d5025bf9b09f1ea842`。[真实投影方程和完整有条件的首球结论](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstActualEnclosure.lean)

### 真实预测曲线的四阶与五阶导数

在两个真实中心管和中心完整矩阵逐项单位模的条件下，对每个单位参数方向，Lean 证明了原投影曲线在零点的四阶导数范数不超过 $110$，以及从零到完整发布半径上每一点的五阶导数范数不超过 $500$。张量使用真实 $U_e$、真实 $-WD^2G[U_e,U_e]$，四阶式的三个项分别带系数 $1,-3,-6$，五阶式带 $10,1,-15$。由同一真实左逆和二至五阶的混合导数界，每个实方向的两项预算分别可压到 $106.803$ 和 $496.616$。4.35 完整源闭包严格核验退出 0，用时 960.10 秒，峰值 3,984,180 KiB，输入 SHA-256 为 `0cab79d51208b565ed1e8a4b2a61efa5f5b6045e6b36de181093fe37421f622a`。[真实中心所有单位方向的高阶导数](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstSourceJetBounds.lean) · [四、五阶精确展开](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasPhysicalPredictorJets.lean)

### 只用直接行差导数的较宽辅助管

对同一份 $21\times64$ 有理候选 $C_0$，以整数 Bareiss 消元精确计算 $9s^2 I-(sC_0)(sC_0)^T$ 的 21 个顺序主子式，全部严格为正。由 Sylvester 判据得 $\|C_0\|_2<3$。全部主子式的位长、摘要和复算方法已入库。结合上述真实扰动的标量归约，三阶预算可取 $16/5$。此处的 21 个主子式由精确整数程序计算；下述独立的 Gram 因子已在 Lean 给出同一候选的三倍算子界。[确切主子式及原半径上的有理数](../notes/seed0-cubic-predictor-proposal.json)

这允许只改图内辅助管，原参数半径 $r$ 和对原存储帧的相位预算 $n$ 均保持不变。取 $\tau=7/2500$，$u=1.000251$、$x=1+10^{-10}$、$\beta=1.319$。若实际投影的直接法向雅可比差按 $q=(28/5)x(ur+\beta r^2/2+x\tau)$ 控制，则 $q<0.613$。用 $16/5,110,500$ 的三至五阶数值形成 Taylor 界 $b_0$ 后，$\tau-b_0-q\tau>5\times10^{-5}$，且 $n-(\beta r^2/2+x\tau+1/7500+r/4000)>9\times10^{-5}$。直接法向估计可沿原各行使用 $|e^{it}-1|\le|t|$，把速度差写成单位有界的复系数乘以两个行差；真实左逆和未投影双线性界提供系数 $(8/5)(7/2)=28/5$。这给出了绕开额外混合张量谱估计的可核查替代推导。原行差的真实微分恒等式与上述三阶系数的对应仍需交给 Lean。

三阶误差推导中的权重项也已连接到真实中心。对实际两根所在的完整中心管，任一真实中心矩阵元素距发布的有理中点不超过 $1/100000$；在真实矩阵逐项单位模时，任一同列的两行 Gram 权重相距不超过 $1/40000$。4.35 源检查退出 0，988.27 秒、峰值 1,649,508 KiB，输入 SHA-256 为 `8868bc84611a3efc0c241995a385dfc0ac0a3a588b3466ce0c95ede0192f8ded`。[真实复权重与发布中点](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicWeights.lean)

对于上述较宽辅助管，Lean 已核实全部原半径上的有理压缩与相位预算，并从管上的真实导数界、零点残差界推出唯一法向零点。该定理可直接用于实 21 维法向空间。4.35 严格检查退出 0，162.89 秒、峰值 1,337,292 KiB，输入 SHA-256 为 `38cd94a48b4411e89af6520da572929b5b0cfafb00ca992c971cdb7faa64f80b`。[直接误差界和唯一法向点](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasDirectTubeBudget.lean)

另以目标 $191/64$ 构造 21 阶整数三角因子 $L$，Lean 对全部 441 个位置重新计算 $NN^T+LL^T-(191s/64)^2I$，逐项证明绝对值小于或等于 $100s$。构造中使用的十进制定点近似仅提出整数因子，最终检查的全是确切整数。源闭包和严格公理核验退出 0，340.62 秒、峰值 2,994,480 KiB，输入 SHA-256 为 `4d32c42358e463a03f3131759dc2e68d7ee01fce3230ce7751fa1b5b6b4cca42`。[原矩阵的 441 个精确 Gram 缺陷](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicSpectralData.lean)

完整的 21×64 源候选现有更尖锐的内核结果。对任意 $x\in\mathbb R^{64}$，`FirstCubicData.spectral_operator` 证明 $\|C_0x\|_2\le3\|x\|_2$。它使用上述整数 Gram 因子的实际全部 441 项，先界定转置的作用，再用实对偶性回到原矩阵。4.35 严格联编退出 0，122.23 秒，峰值 3,374,392 KiB，输入 SHA-256 为 `b73b9c9c0c78003128db30485bfcd6c7469436d01927ad0eee0723252332084e`。[原三阶候选的 3 倍上界](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicSpectral.lean)
