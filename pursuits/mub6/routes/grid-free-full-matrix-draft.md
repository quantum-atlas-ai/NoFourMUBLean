# 无网格八中心覆盖：完整矩阵半径与循环相位桥（603:G35）

本页最初用于保全未发表草稿 `mub6_no_grid_unpublished_draft.zip` 的核心数学内容（原附件 SHA-256 为 `8808c2d876af4d9d4791412618f6aca10d669867581de51ea8588f5e856402ab`，原文读取基线提交为 `fd591e4ae714e9a8b6fb67872c770420afa496b8`）。在此基础上，本页记录本轮将草稿中的完整矩阵半径、弦长至循环相位桥以及六次单位根 Fourier 置换轨道形式化为 Lean 公共定理（编号 `603:G35`）的数学范围与适用边界。

## 已证核心与非验收范围

前期工作 [G34](signed-seed-grid-free.md) 证明了直接 polar 比较误差小于 1/16、在小残差下系数可按 1/5 舍入，以及真实下块距 8 个酉中心之一的距离小于 1/4。在此基础上，本轮新增模块 [`SignedSeedGridFreeFullMatrix`](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SignedSeedGridFreeFullMatrix.lean) 与 [`SignedSeedCenterFourier`](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SignedSeedCenterFourier.lean) 已完成以下 Lean 公共定理的严格证明（对应回归测试见 [`MUB6SignedSeedFullMatrixRegression`](../../../verification/QatlasOpenQuestionTests/MUB6SignedSeedFullMatrixRegression.lean)）：

1. **完整 6×6 矩阵分块 Frobenius 分解与紧化半径（`< 1/6`）**：
   - `completion_block_frobenius_sq`：精确建立矩阵分块 Frobenius 范数分解恒等式 `‖M‖_F² = ‖E‖_F² + ‖B‖_F² + ‖C‖_F² + ‖D‖_F²`。
   - `actual_source_grid_free_lower_block_sharp`：在顶点 `U = vertex b` 处直接实例化三块正交平方分解，省去先三角不等式再平方的放大，得到紧化下块界 `‖completionBlockD H - comparison (vertex b)‖_F² < 637569 / 26214400 < (161/1024)²`。
   - `actual_source_grid_free_full_matrix`：结合 seed 块位移界 `seed_block_displacement_sq_bound`（`≤ (1/32)²`），严格证明对 signed seed 闭球 `Σ s_k² ≤ (1/32)²` 内的任意实际 Hadamard 源 `H`，均存在使 `goodSigns b = true` 的符号向量 `b`，满足 `‖H - fullCenter b‖_F² < 663169 / 26214400 < 1/36`，即全矩阵 Frobenius 距离 `‖H - fullCenter b‖_F < 1/6`。
2. **弦距下界与逐元素主值循环相位桥（`< 1/36 < 3/100`）**：
   - `cycle_chord_norm_lower` / `cycle_chord_normSq_lower`：在区间 `|φ| ≤ 1/6` 上证明圆弧弦长凹性不等式 `6|φ| ≤ ‖exp(2πiφ) - 1‖` 与模方界 `36 φ² ≤ normSq(h - c)`。
   - `full_matrix_cycles_phase_bound` 与 `actual_source_grid_free_full_matrix_with_cycles_phase`：利用主值相位提取函数 `principalCyclePhase`，构造出逐项满足 `|φ i j| ≤ 1/6` 且 `H i j = fullCenter b i j * exp(2πi φ i j)` 的循环相位矩阵，并证明其满足平方和界 `∑ i, ∑ j, (φ i j)² < (1/36)²` 及 `ℓ₂` 范数界 `√(∑ i, ∑ j, (φ i j)²) < 1/36 < 3/100`。
3. **八个酉中心的 Fourier 识别、单置换轨道与复 Hadamard 恒等式**：
   - `canonicalCenter_eq_fourier` / `fullCenter_canonicalSigns_fourier`：证明标准符号中心 `H₀ = fullCenter canonicalSigns` 严格满足 `(H₀)_{ij} = ζ₆^(ρ_i κ_j)`，其中六次单位根为 `ζ₆ = (1 + i√3)/2`，置换向量分别为 `ρ = (0,3,4,2,1,5)` 与 `κ = (0,3,2,4,5,1)`。
   - `fullCenter_eq_submatrix_canonical` / `fullCenter_fourier_orbit`：证明全部 8 个使 `goodSigns b = true` 的中心，均位于由交换行对 `(2,3)`、`(4,5)` 与列对 `(4,5)` 生成的标准 Fourier 中心的单一置换轨道中。
   - `fullCenter_is_complex_hadamard`：证明全部 8 个中心 `fullCenter b` 均为真正的 6×6 复 Hadamard 矩阵，满足 `(fullCenter b)ᴴ * fullCenter b = 6I`、`fullCenter b * (fullCenter b)ᴴ = 6I` 且各项模方均为 1。
4. **Fourier 周期相位表示与 Stage C 归一化列向量循环相位球（`MUB6Global.InBall`）**：
   - `zeta6_eq_phase`、`canonicalCenter_eq_phase`、`fullCenter_eq_phase` 与 `normalizeHadamard_fullCenter_eq_cycleVector`：证明标准中心 `canonicalCenter` 与全部 8 个中心 `fullCenter b` 的矩阵元严格满足 `(fullCenter b i j) = MUB6Phase.phase (2 * π * fullCenterCyclePhase b i j)`，其归一化列向量严格等于 Stage C 规范基向量 `MUB6Global.cycleVector (fun i => fullCenterCyclePhase b i j)`。
   - `normalizeHadamard_column_inBall` 与 `actual_source_columns_in_cycle_ball`：对每列主值相位偏移减去其列均值 $\mu_j = \frac{1}{6}\sum_i \varphi_{ij}$，利用方差非负约化不等式 $\sum_i (\varphi_{ij} - \mu_j)^2 \le \sum_i \varphi_{ij}^2$，严格证明在闭球 `Σ s_k² ≤ (1/32)²` 内任意实际源 $H$ 的全部 6 个归一化列向量，均直接落入 Stage C 零均值循环相位球 `MUB6Global.InBall (fun i => fullCenterCyclePhase b i j) (1 / 36)`（其有效半径满足 $< 1/36 < 3/100 < 1/10$）。

**非验收范围**：上述成果严格限定在固定 signed seed 闭球 `Σ s_k² ≤ (1/32)²` 内的局部覆盖范围内。Stage C 的水平规范化、切向矩阵近似正交性、全体候选球覆盖、相容图排除以及其他 seed 中心的全局覆盖义务依然未闭合；绝不可凭此宣称六维任意四基不存在或已证明 $N(6)=3$。

## 1. 与 G33/G34 相同的实际输入

H 为任意 6×6 复矩阵，所有元素模方 1，双 Gram 等式为 6I。
E/B/C 与 signed 中心 `a=-1,b=c=(1,1,-1,-1)` 通过同一个
九维弧度位移 s 匹配，且 `Σs_k²≤R²`，R=1/32。
这些是同一特定源区域的条件，不是对任意第二基的全局限制。
拟证明：存在八个固定中心中的完整 Hadamard H_S，使
`‖H−H_S‖F² < 663169/26214400 < 1/36`，从而 `‖H−H_S‖F<1/6`。
进一步拟取得逐元素 cycles 相位 φ，H=H_S·exp(2πiφ)，`‖φ‖₂<1/36`。

## 2. 保留正交平方误差，不先量化四角度

固定显式核框架 K 与规范逆 G，令
`D(W)=−C0 E0† G†+√6 K W K†`，`Y=K†Dactual K`。
已有三个正交分量恒等式表明，对任意同一 W，
`‖Dactual−D(W)‖F²=T+‖Y−√6W‖F²`，其中 T 与 W 无关。
由已证 joint-span 界，T≤a₀²，`a₀=R(√6+A*)/2`，
`A*=min(2,‖E0‖+R)`；本中心 `‖E0‖=√2`。
取 PSD deficit 的真实 polar V，`‖Y−√6V‖F≤p`，
`q=R²(1+(A*²+6)/4)`，`p=q/(√6+√(6−q))`。
于是 `z₀²=‖Dactual−D(V)‖F²≤a₀²+p²`，没有网格误差 `6π/N`。
常数界使用 √2<17/12、A*<29/20、√6<49/20、a₀≤39/640，
q≤7/2048<1/256、分母>4，故 p<1/1024，
`z₀²<97369/26214400<(1/16)²`。

## 3. 同一 polar 的小残差舍入

精确恒等式为 `E(D(V))=Σ[9(|Vij|²−1/2)²+6(Re Vij)²]`。
真实 flat 下块给 `E≤(2+z₀)²z₀²<(33/256)²=1089/65536<1/8`。
对一个 entry，记 a=(Re u)²、t=|u|²−1/2、y=|Im u|、r=1/√2。
则 a≤1/48、t²≤1/72<1/64、y²=1/2+t−a≥17/48>1/4，
y+r≥1，且 `(y−r)(y+r)=t−a`。按虚部符号舍入 Sij=±ir，
`|u−Sij|²≤a+(t−a)²≤a+(3/2)t²+3a²≤17a/16+(3/2)t²≤(6a+9t²)/5`。
全部 entry 一起求和得到 `‖V−S‖F²≤E/5<1089/327680<1`。
由 V 酉及 Neumann 判据，S 非奇异；16个符号矩阵中恰8个满足酉性。
这些 scalar/rounding 核心已由 G34 实际证明；完整 H 的后续组合仍待验。

## 4. 待装配的完整 H 界和相位界

舍入只改变 kernel 分量，拟沿同一正交分解保留
`‖Dactual−D(S)‖F²≤a₀²+(p+√6‖V−S‖F)²`。
由 `6‖V−S‖F²<3267/163840<(73/512)²`，kernel 分量小于147/1024。
E/B/C 的 joint 平方预算仍为 R²；全部 H 的总误差应满足
`R²+(39/640)²+(147/1024)²=663169/26214400<1/36`。
要验收这一步，必须在实际完整矩阵上证明块拼接和同一 S 的对应，
不能把独立存在的 V、S、各块与中心拼接成不存在的共同见证。

对两个单位复数，弦距 d<1 给主值角 |θ|<π/3。
正弦在 [0,π/6] 上的弦下界给 `d=2sin(|θ|/2)≥3|θ|/π`，
故 cycles 位移 `|φ|=|θ|/(2π)≤d/6`。
若上面的完整 H 界及逐元素主值选择装配成功，则 `‖φ‖₂<1/36<0.03`。
这只匹配原 Stage C 的一个半径范围；水平规范、切向矩阵近似正交性、
法向误差、全候选覆盖和最终兼容图条件仍是独立的未完成义务。

## 5. 八中心共同原型：有限实验，不是全域分类

取 `S0=(i/√2)[[1,1],[1,-1]]`，并按 E0/B0/C0/D(S0) 拼接 H0。
精确整数环实验核验 `H0_ij=ζ6^(ρ_i κ_j)`，
ρ=(0,3,4,2,1,5)，κ=(0,3,2,4,5,1)。
一般合法符号 a,b,c,d 满足 abcd=−1，
`S=diag(a,c)·S0·diag(1,ab)`；尾部两对行和末对列的交换
实现完整 H 的同一置换轨道。程序用整数对表示 `A+B√(-3)`，
存储 2H，检查每项模方4、Gram为24I及全部8个置换/Fourier身份。
这不证明附近所有源不可扩展，也不构成新的 Hadamard 分类。

## 6. 恢复入口

有限验算脚本参见历史复现资料 [exact-checks](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/experiments/no-grid-exact-checks.py) 与本仓脚本 [exclusion-coverage-bridge-checks.py](exclusion-coverage-bridge-checks.py)。
若需正式引用完整 6×6 矩阵 `< 1/6` Frobenius 距离界、`< 1/36` 循环相位桥以及八中心复 Hadamard 置换轨道定理，请调用模块 `SignedSeedGridFreeFullMatrix`、`SignedSeedCenterFourier`，以及同输入桥定理 `MUB6ExclusionCoverageBridge.signed_seed_full_matrix_same_input_bridge`。
