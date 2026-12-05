# Semidirect HSP 的通用模型与辅助闭包

本目录的 29 个模块保存半直积群、有限群上的矩阵态与 PGM、纤维计数、Fourier/ρ 谱和通用误差不等式的完整辅助闭包。它们由 `pursuits/semidirect-hsp/` 的固定研究源抽取，保留 `G0R0`、`G1T40` 等原公开命名空间；模块逐项来源和声明级覆盖见[收编记录](../../../pursuits/semidirect-hsp/consolidation.md#module-map)。本题固定成本/P7 实现账本与混合实例见证的八个完整文件另保留在 OpenQuestions，内部通用候选待独立抽取，不由“只含算术”推定整文件均为通用接口。

主要入口包括 `G0R0a`/`G0R0b` 的群作用模型，`G1R1` 的矩阵与陪集模型，`G1T40.theorem40` 的相位求和公式，`G4Interface.PGMRoot`、`G12` 和 `G13` 的谱分解/广义逆与 YKL 接口，以及 `Lambda3` 的局部代数核。接口前提、谱分解数据和计数归一化均保持在实际声明中；名称含有“实现”或“下界”的文件不表示已经证明量子电路复杂度下界。

`G1T40` / `Prop41Lean` 的 prime 编号对应来源中对循环结果的两分量推广，实际合同量化任意双特征标、商群尺寸和两张 `M` 表；没有本题 C₂/`ν`/效率域的实例化前提。此处是通用系综和纤维界，不凭 Theorem/Proposition 编号将它们改称既有论文的专属重建。

这些模块仅依赖 Mathlib 与本目录内模块，不能反向 import OpenQuestions。拟由 `qatlas-promote-to-dev` 按整文件闭包另行盘点；本次未向 Dev 提交、未宣称 Public 已接收。问题专属反例、边界与组合定理从 `QatlibOpenQuestions.OpenQuestions.SemidirectHSP` 消费本目录。
