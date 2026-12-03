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

97 个种子可以把 SC175 用作局部的四基排除。现有 `SeedBallCert` 的字段直接要求 `StageCCert`，后者还要对允许扰动提供树和图。要真正省去这 97 次局部 Stage C 计算，覆盖消费者必须接收由 SC175 推出的局部排除，并保留其他种子的原树证书。还需要建立这些真实种子的 C1 与边界转移。当前整表包含与外点分类由精确算术程序完成，其 Lean 实例与原版消费者正在接合。[原种子证书](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean)

在 OQ 根目录下复验，`$upstream` 指向含固定发布提交的 NoFourMUBS 检出。

```bash
python3 -B pursuits/mub6/experiments/check_fourier_seed_reuse.py pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz
python3 -I -B -O pursuits/mub6/audit/fourier_seed_enclosures.py "$upstream" pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz pursuits/mub6/notes/fourier-seed-enclosures.json.gz pursuits/mub6/notes/fourier-envelope-outside-directions.json
```
