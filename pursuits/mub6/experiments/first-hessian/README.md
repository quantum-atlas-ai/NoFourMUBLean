# 第一个发布种子的二阶法向坐标提案

[种子 0 的定点数据](../../notes/seed0-normal-tangent-proposals.json.gz) 在 `normal_hessian` 给出 21×16 个整数，公分母为 2³²。行按发布的 21 个法向坐标排列，列顺序为 4a+b。原始 gzip 的 SHA-256 为 `eab010d5a006c0df3d51d0846e08d0e5df8db4c95644828e5eef16f8d57c5e1a`。

[Lean 模块](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianBound.lean) 对任意实 16 向量证明 ‖Z₂v‖₂ ≤ (13129/10000)‖v‖₂。`proposal` 是这 336 项直接除以 2³²。证明为另一个 16×16 有理矩阵 L 检查 Z₂ᵀZ₂ + LᵀL 与 (5377/4096)²I 的 256 个元素，逐项偏差至多为 2⁻²⁷。对任意 v，用 (∑|vᵢ|)² ≤ 16∑vᵢ² 控制偏差，再用 ‖Lv‖₂² ≥ 0 消去松弛项。这样给出二阶坐标提案的界。将其用于实际中心 Hessian 的误差估计还需要切向提案误差与二阶导数余项。

从仓根运行以下命令可逐字比对 Lean 整数表。脚本只使用 Python 标准库，在 2³² 格点上用整数开方和带余除法确定三角矩阵，再独立检查 256 项。最大绝对整数残差为 4,076,464,282，公分母为 2⁶⁴。

```sh
python3 pursuits/mub6/experiments/first-hessian/check_gram.py \
  pursuits/mub6/notes/seed0-normal-tangent-proposals.json.gz \
  QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianBound.lean
```
