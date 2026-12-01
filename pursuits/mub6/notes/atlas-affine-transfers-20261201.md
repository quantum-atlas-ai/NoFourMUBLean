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
- [非零绕数的 Lean 实例](../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransferWinding.lean)选取源 seed 1127 的 cap 5，目标 seed 1674，绕数 $(0,0,0,-1)$。两个有理端点各自核查了 Gram 恒等式和原始两球的框架方程。`pi_interpolation` 用 Mathlib 的严格界定位真实 $\pi$，`frame_at_pi` 确认插值后的物理坐标差正好带有 $2\pi N$，`maps_inside_pi` 对此帽上全部齐次实点给出严格目标范数界。真实绕数和整个单位球面的连续量词都进入了定理。[严格公理回归](../../../verification/QatlibOpenQuestionsTests/MUB6AtlasAffineTransferRegression.lean)
- 生成器接受 `--lean-cap SEED CAP --output File.lean`，也可用 `--lean-seeds START STOP --output DIR` 按半开种子区间生成。零绕数文件含单次 Gram 分解，非零绕数文件含两个分解、真实 $\pi$ 的插值定理和框架方程。全范围 `0 2775` 已实际生成 13,519 个独立 Lean 模块，其中 87 个带绕数。最终生成的源码共 184,500,827 字节。对按文件名排序的每一项依次拼接 UTF-8 文件名、一个零字节和该文件的二进制 SHA-256 摘要，所得 SHA-256 为 `8a75c85c84c234b0f8973f1871e864aaf933283b0da6625ef5633f41fd7ee105`。可在外部构建目录按需生成并分片检查。
- 全部 13,519 个 T0 的精确有理检查已完成，Lean 内逐项验过上述两个实例，剩余 13,517 个模块仍待完整内核重放。从全部上游球记录到 Lean 的统一读取、T1/T3 转移、覆盖与内部排除还要分别接入总定理。
