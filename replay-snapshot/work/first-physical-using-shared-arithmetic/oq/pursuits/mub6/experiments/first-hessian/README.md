# 第一个发布种子的二阶法向坐标提案

[种子 0 的定点数据](../../notes/seed0-normal-tangent-proposals.json.gz) 在 `normal_hessian` 给出 21×16 个整数，公分母为 2³²。行按发布的 21 个法向坐标排列，列顺序为 4a+b。原始 gzip 的 SHA-256 为 `eab010d5a006c0df3d51d0846e08d0e5df8db4c95644828e5eef16f8d57c5e1a`。

[Lean 模块](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianBound.lean) 对任意实 16 向量证明 ‖Z₂v‖₂ ≤ (13129/10000)‖v‖₂。`proposal` 是这 336 项直接除以 2³²。证明为另一个 16×16 有理矩阵 L 检查 Z₂ᵀZ₂ + LᵀL 与 (5377/4096)²I 的 256 个元素，逐项偏差至多为 2⁻²⁷。对任意 v，用 (∑|vᵢ|)² ≤ 16∑vᵢ² 控制偏差，再用 ‖Lv‖₂² ≥ 0 消去松弛项。这样给出二阶坐标提案的界。将其用于实际中心 Hessian 的误差估计还需要切向提案误差与二阶导数余项。

从仓根运行以下命令可逐字比对 Lean 整数表。脚本只使用 Python 标准库，在 2³² 格点上用整数开方和带余除法确定三角矩阵，再独立检查 256 项。最大绝对整数残差为 4,076,464,282，公分母为 2⁶⁴。

```sh
python3 pursuits/mub6/experiments/first-hessian/check_gram.py \
  pursuits/mub6/notes/seed0-normal-tangent-proposals.json.gz \
  QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianBound.lean
```

## 两侧中心盒上的精确投影消去

原程序先从水平、竖直两组侧向输入构造物理矩阵 H，取 15 个行对的逐列乘积作为复权重，再把行 Gram 方程的实部和虚部依次放进 30 行实 Jacobian J。X 是固定的 36×21 法向矩阵，W 是 JX 的规范左逆。程序由此计算真实切向矩阵 Ue 和真实法向二阶系数 h₂。上节的 `normal_hessian` 是用于误差估计的定点近似，两种矩阵在 Lean 中有各自的定义。[发布源码](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py#L298-L307)

对两个指定实中心盒中的每一对侧向输入，规范左逆满足 WJX＝I。真实切向矩阵满足 WJUe＝0。记 S 为 30×16 的原始 Gram 二阶张量，其第 4i+j 列由 Ue 的第 i、j 列配对给出；由 h₂＝−WS 得 W(JXh₂+S)＝0。[两项投影的 Lean 证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstProjectionCancellation.lean) · [完整源依赖闭包核验回执](projected-matrices-verification.json)

由此得到每一真实方向上的两个导数。曲线逐列使用 H 的冻结复权重和真实行差；每个复相位项按 a·t+b·t²/2 推进。Lean 分别展开每个行对的实部和虚部，核对原程序的速度、加速度，以及真实法向矩阵和全部 16 列的顺序。对每个实四维方向，21 维投影行和在 t＝0 的一阶与二阶导数都等于零。[相位曲线和两个 HasDerivAt 定理](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstProjectedJets.lean) · [源码闭包、严格公理检查和回执](projected-jets-verification.json)

## 真实左逆与定点左逆的算子误差

令 A 为两侧中心盒中的真实 30×21 法向 Jacobian，W 为其规范左逆，Wq 为已保存的定点候选。对任意实 30 维向量 y，Lean 核得 ‖(W−Wq)y‖₂ ≤ (31/20000)‖y‖₂。证明先用实际复数包围和冻结的 X 列差分别约束 630 个 Jacobian 系数，从而得到 A 与精确有理中点的算子误差 301/10⁶。精确有理 Gram 恒等式和余量平方和还给出候选正规方程的算子误差 15/10⁹。两项均在 Lean 中转移到实数并代入规范左逆的扰动定理。[真实左逆误差证明](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstInverseGap.lean) · [完整源闭包核验回执](inverse-gap-verification.json)

## 真实三阶导数与定点候选的差

对两侧中心盒中的实际平坦矩阵 H 以及任意单位四维方向 p，比较两条三阶输出。真实输出使用规范左逆、H 的复行权重、真实切向量 A 和真实加速度 B。候选输出使用定点左逆 Wq、原中心中点的复行权重、由原切向提案得到的 A₀，以及由定点 Z₂ 和冻结矩阵 X 得到的 B₀。[发布程序的行求和与导数](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball.py#L185-L212)

在 t＝0，三阶导数有一个系数为 −3 的双线性项和一个含 −i 的三线性项。逐项更换左逆、行权重、切向量与曲率后，双线性差至多约 0.042827955，三线性差至多约 0.013986075。加上前项的系数 3，精确有理上界为 22795189935931931/160000000000000000，严格低于 0.143。[导数展开和误差预算](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCubicPerturbation.lean) · [真实单位方向上的三阶比较](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicGap.lean) · [源码闭包和成功回执](cubic-gap-verification.json)
