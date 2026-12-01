# 六维 MUB 全域覆盖中的同角转移

一条 T0 记录把同一角坐标送入另一种子球内部。以下计算使用 Cárdenes Wuttig 和 Tindall 发布的 2,775 个种子球的数据，固定压缩证书 SHA-256 为 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。球的角中心、四阶实框架、半径和帽数据中的十六进制浮点字符串均按其精确二进有理值读取。[原始证书](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/seed_atlas_certificate.json.gz) · [边界转移的原始定义](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Transfer.lean)

## 单帽证明

设源球为 $(c_j,M_j,r_j)$，目标球为 $(c_l,M_l,r_l)$，角绕数为 $N\in\mathbb Z^4$。源球边界点表示成 $w=r_j x$，其中 $\|x\|=1$。本帽是 $v^T x\ge h$，方向 $v$ 不作归一化。令 $z=(x,1)$，取精确仿射矩阵
\[
K(\pi)=r_l^{-1}M_l^{-1}\,[r_j M_j\mid c_j-c_l+2\pi N].
\]
这给出 $c_l+M_l r_l K(\pi)z=c_j+M_j r_jx+2\pi N$。两球定向相同，所以本项仅需证 $\|K(\pi)z\|^2<1$。

将源证书的球面乘子记为 $\lambda$，另取非负有理帽乘子 $m$ 近似原来的 $\mu/\|v\|$；证明只要求 $m\ge0$。取 $s=(1+s_{\rm source})/2<1$，对齐次二次型
\[
s z_4^2-\|Kz\|^2+\lambda(\|x\|^2-z_4^2)-m z_4(v^Tx-hz_4)
\]
做精确有理 $LDL^T$ 分解。在 $z_4=1$ 和 $\|x\|=1$ 时，正半定及帽条件推出 $\|Kz\|^2\le s<1$。当 $N\ne0$ 时只需分别给 $3.14159265358979323846$ 和 $3.14159265358979323847$ 这两个有理端点出证。$K(t)z$ 对 $t$ 仿射，平方范数的凸性保证中间每一点（包括 $\pi$）也严格落在目标球内。Mathlib 的 `Real.pi_gt_d20` 和 `Real.pi_lt_d20` 给出所用的严格包络。

## 可复核范围

- [精确检查程序](../experiments/atlas_affine_transfers.py)校验压缩文件哈希，按真实 `group_index` 与 `target` 取目标，逐条检查定向、半径、乘子和五个正主元。全量重放通过 13,432 条零绕数 T0，以及 87 条非零绕数 T0 的两端。运行命令为 `python3 -B pursuits/mub6/experiments/atlas_affine_transfers.py /path/to/seed_atlas_certificate.json.gz`。
- [Lean 模块](../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransfer.lean)证明从有理系数 Gram 恒等式与非负乘子推出整个连续实帽上的范数界，也证明两端之间的严格球内插值。内置证书来自源 seed 0 的 cap 0（第 9 号组，目标 seed 11，索引均从零开始）。其中 `FirstCap.check` 和 `FirstCap.frame_eq` 分别核系数恒等式、权重与实际源/目标框架及中心方程，`FirstCap.maps_inside` 对齐次坐标给出严格结论，`FirstCap.maps_unit_cap` 将它应用到普通四维单位球面上的原始帽不等式。2026-12-01 用共享池内的 Lean 4.35.0 将模块和[严格回归](../../../verification/QatlibOpenQuestionsTests/MUB6AtlasAffineTransferRegression.lean)的实际声明一起重放，四维单位球面定理的依赖公理为 `propext`、`Classical.choice`、`Quot.sound`。向上述命令追加 `--lean-first <out.lean>` 可以重新生成模块中的该段数据和声明。
- 全部 13,519 个 T0 的有理检查目前由 Python 执行。Lean 内当前实例化一条 T0；其余实例、从全部上游球记录到 Lean 的统一读取、T1/T3 转移、覆盖与内部排除还要分别接入总定理。
