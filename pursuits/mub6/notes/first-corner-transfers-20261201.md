# MUB6 两条不同角点转移的连续包含条件

固定作者仓库提交 `827b48379bf52fc0272654afe54f682f7eb77036`，以及证书 `seed_atlas_certificate.json.gz` 的 SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。按源种子和帽在原数组中的顺序，找出首条从种子出发的 T1 和 T3。下表索引从零开始。T1 的目标也是种子，T3 的目标是傅里叶点附近的边图。原证书分别有 83,979 条和 282 条这样的种子出发转移。[作者证书与程序](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas)

| 类型 | 源种子、帽、转移组 | 目标 | 角点行、列 | 参数绕数 | 224 位 Arb 重放 |
|---|---|---|---|---|---|
| T1 | 0、8、19 | 种子 501 | (5,3,4)、(3,5,4)，取共轭 | (0,−1,−1,−1) | 目标球内裕量 > 0.00001099，两项定向裕量均 > 8.27 |
| T3 | 2346、0、44 | 边图 0 | (4,5,0)、(5,2,3)，取共轭 | (0,−1,0) | 目标参数球内裕量 > 0.00000190，相对相位距离上限 3/20 的裕量 > 0.01870 |

T1 的原始帽在四维单位球面上满足 $v\cdot x\ge h$，其中 $v=(-662206158,301675433,-759189329,-216859412)$、$h=5883201296952175/8388608$。T3 的 $v=(-695091453,498471194,551749139,341860693)$、$h=7261707962125699/16777216$。两例的四行角点相位矩阵都由去相位与共轭重新推出，并逐项与作者程序的 $4\times36$ 整数矩阵比较。两组角点线性形式分别作用于实际完成矩阵的相位。T3 相位距离还使用独立的六行六列置换和 36 项绕数，均保存在[实际输入与重放结果](first-corner-transfers-20261201.json)。

## 两例实际需要的连续命题

设 $w=r_j x$，其中 $\|x\|_2=1$ 且 $v\cdot x\ge h$。两例共同的第一项缺口是对每个这样的 $w$ 给出同一支匹配完成的实相位提升 $Q(w)$，使其代表源种子，且满足与原始绕数相容的正规形 $Q_0+Uw+H_2[w,w]/2+Xz(w)$ 和一致余项界。作者的 `patches.normal_form` 通过区间运算重算中心、左右定向、压缩映射、自变量导数和相位选择。两条源种子的完整 C1 检查均已重放，得到 `wholeball`，相位提升与存储近似的距离界分别约为 0.00718539 和 0.00410287。Lean 还需要将这些数值条件实例化到发布证明所用的完成以及同一真实源球。[正规形的实现](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/patches.py#L22-L103)

- 对 T1，需要对每个帽上点构造 $K$，证明源种子的 `RepO` 和目标种子 501 的 `CornerIn`。后者要求去相位后前三行前三列来自目标开球内的四维坐标，右上的 $\operatorname{Im}\Psi$ 与转置左下的 $\operatorname{Im}\Psi$ 分别取指定的相反符号。该帽采用 `polynomial` 模式及按目标方向加权的误差，224 位重放得到目标误差上界 0.003977537 和最小 LDL 主元下界 $1.23\times10^{-10}$。[Lean 目标](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Transfer.lean#L90-L116)
- 对 T3，需要对每个帽上点构造 $Q$，证明源种子的 `RepO` 和边图 0 的 `EdgeInQ`。后者要求给定置换与 36 项绕数后，水平投影 $\delta$ 满足 $\|\delta\|_F<R_G$，同时证明 $\eta(\delta)$ 属于边图开参数球的像。原程序在此帽同时检验参数坐标与物理距离的两个 $5\times5$ 证书。距离使用 $3/20<R_G$；图半径 $R_G=0.45$。四个参数来自三个角点线性形式加 $2\pi N-\pi(1,2,2)/3$ 和第四项 $-2\operatorname{Im}\Psi$。此帽的实际模式为 `local_sphere`，使用局部 Hessian 界。另对目标边图单独重放 C1e，得到 `wholeball`、$n_{\rm cert}<0.02552$、$q<0.261$、$\sigma_D>0.810$。将此图的存在性、坐标提取和误差界接到 Lean 的实函数上仍待完成。[Lean 目标](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean#L36-L38) · [作者的 T3 实现](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/cap_t3.py)

## 三个实际的一次近似及其误差条件

取作者在原帽上重算的一次近似 $F x+d$，将每个系数舍入到可精确表示的二进制有理数。球面坐标和齐次末坐标的绝对值均不超过 1，因此所有系数舍入误差绝对值之和控制输出误差的欧氏长度。把此项与区间验证器给出的归一化泰勒误差相加，向上取整为有理预算 $b$。

| 归一化输出 | 维数 | Arb 总误差上界 | Lean 证书中的有理预算 $b$ |
|---|---:|---:|---|
| T1 目标种子参数 | 4 | 0.039775366 | 39777/1000000 |
| T3 边图参数 | 4 | 0.111946133 | 27987/250000 |
| T3 相位距离向量，按 3/20 归一化 | 36 | 0.095519447 | 95521/1000000 |

用 $1-b$ 除一次近似，针对每个实际帽重新计算精确有理 $5\times5$ 正定 Gram 证书。若 $z=(x,1)$ 为其任一点，且任意扰动 $e$ 的欧氏长度小于 $b$，则原有理近似与 $e$ 之和的欧氏长度小于 1。由两个单位开球内点的凸组合直接得到此命题。各例的 $F,d$、帽平面、误差预算、五个有理主元与分解因子均写入[Lean 模块](../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasFirstCornerPredictors.lean)。这项结论保留了源帽上所有实点的量词；把其中的扰动取作真实非线性完成的点态余项，还需前述相位提升、全帽泰勒误差界和分支识别。

T1 还需两项定向。对右上块和转置左下块，重算签名函数 $\operatorname{Im}\Psi$ 的中心、梯度和作者的二阶误差界。舍入后的四个斜率记为 $a_i$，常数记为 $c$。两项绝对误差预算分别为 $113523/10^6$ 和 $55987/500000$。两边分别满足精确有理不等式 $c-\sum_i|a_i|-b>7.96$，所以对单位球面上的每个 $x$ 以及 $|\eta|\le b$ 都有 $c+\sum_i a_i x_i+\eta>7.96$。这给出原帽上两个带误差有理预测的符号。把两符号确认为真实完成的两个 $\Psi$ 符号，仍须核验相应余项。

2026-12-01 在 OQ 共享池内以 Lean 4.35.0 和严格警告运行三个有理 Gram 证书，逐项检查数据、正主元、缩放恒等式和全帽上的扰动定理，三个定理均只使用 `propext`、`Classical.choice`、`Quot.sound`，监督调用耗时 99.26 秒，峰值 RSS 1,216,708 KiB。加入两条定向定理后重新检查全部三个因子分解及五条带扰动的实数结论，严格回归的公理白名单全部通过，耗时 85.28 秒，峰值 RSS 1,228,128 KiB。[内核回归](../../../verification/QatlibOpenQuestionsTests/MUB6AtlasFirstCornerPredictorsRegression.lean)

## 复现

使用作者完整检出以及仓根的 `requirements.txt`。重放程序依据固定提交、已跟踪证明代码和压缩包的哈希验证输入；下列命令在 Python 3.12、NumPy 2.2.6、python-flint 0.9.0、mpmath 1.3.0、SymPy 1.14.0 下运行通过。十六进制字符串为精确二进制有理输入；JSON 的十进制裕量列是 Arb 区间输出的数值界。

```bash
python -B pursuits/mub6/experiments/replay_first_corner_transfers.py /path/to/NoFourMUBS \
  --edge-c1 --lean-output /tmp/AtlasFirstCornerPredictors.lean > /tmp/first-corner-transfers.json
```
