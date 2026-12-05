# Tao 矩阵的 155 个实际中心与 13/10 整数图

对于 [Tao 筛的原始记录](../experiments/tao-clique/graph.json)中按原顺序排列的 155 个五坐标中心，取 $q=10^8$。两个中心 $a,b$ 在第 $i$ 个坐标上的相位指标为 $k_i=6((b_i-a_i)\bmod 96)$。设 $(x_k,y_k)$ 是同一份 [576 项整数相位表](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoIntegerPhaseData.lean)的第 $k$ 行。去相位固定了首坐标，其相位为 0，整数表项为 $(q,0)$。两个实际中心对应

$$
s_x=q+\sum_{i=1}^5 x_{k_i},\qquad s_y=\sum_{i=1}^5 y_{k_i}.
$$

在本图中，仅当 $a\ne b$ 且 $100(s_x^2+s_y^2)\le169q^2$ 时连接一条边。[Lean 输入与精确判据](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoWideGraphData.lean)

| 有限数据 | 范围或结果 |
|---|---:|
| 实际中心 | 155 |
| 无序异点对 | 11,935 |
| 包含反向与对角线的有序对 | 24,025 |
| 边 | 2,607 |
| 原 70 边在此图中的保留数 | 70 |
| 可用三色覆盖的开邻域 | 51 |
| 可用四色覆盖的开邻域 | 104 |
| 合并后全图独立集模板 | 420 |

**核对整数判据与图。** `basisPhases a b` 以 0 为首个指标，其余五项直接由两个中心的原始坐标构造。`basis_sum_re` 和 `basis_sum_im` 把六个整数相位的和识别为 `pairSum a b` 的两个分量。`adjacent_iff` 从 `TaoPhaseGrid.integerTable` 逐对重新检查整数平方阈值，并证明读出的相邻位恰好等价于异点和该阈值的合取。两方向均检查，没有借用图的对称性。155 个中心的 775 个坐标都在 0 到 95 内。[Lean 证明](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoWideGraph.lean)

**核对无六团。** 对每一顶点，开邻域在这张图内能用四个独立集覆盖；再给该顶点一个包含它的独立集，合计五个就能覆盖包含它本身的闭邻域。若六个顶点两两相邻，它们都落入任一所选顶点的闭邻域，必有两个落入同一独立集而矛盾。核查全部 420 个模板、每个闭邻域的五模板覆盖以及对角线上阈值不成立后，`no_six_threshold_any` 直接排除任意六个标签的全部非对角阈值，无需调用方先给出标签函数的单射性。[严格回归](../../../verification/QatlibOpenQuestionsTests/MUB6TaoWideGraphRegression.lean)

[提取程序](../experiments/tao-clique/export_wide_graph.py)固定输入 `graph.json` 的 SHA-256 为 `9d6f10ed7505a4b716f86837196aab064a3a40f1f13482f4c81c5b6e195dc627`。按原顺序将中心的五个坐标分别写成一个无符号字节，摘要为 `7ed82914a90b0993bb3a1c2a0840e4f647af52a25b064c616713366c184c2669`。每条图的邻接行写成 20 字节小端无符号整数，摘要为 `22ee5723e740aa8bcdfeb68ea2082296f2b4075fc6b9a987b030a92261c3a5e8`。另外用独立递增下标搜索直接计数，得到六种团大小的个数分别为 155、2,607、6,060、466、0、0。无五团的计数由该整数程序提供。

2026-12-01，OQ 共享池以 Lean 4.35.0、一个线程和严格警告重放数据、证明及回归的合并源码，退出码为 0。52 个区间核查全部有序对，Lean 内部单调时钟计时 732.179 秒；35 个区间核查全部独立集，计时 18.898 秒。整次监督调用耗时 808.74 秒，峰值 RSS 为 1,823,288 KiB。两个无六团定理的公理清单均为 `propext`、`Classical.choice`、`Quot.sound`。严格回归还核了阈值内外各一组最接近边界的整数和。

这条有限图结论使用精确整数中心和相位表。用于排除 Tao 矩阵的附加无偏基时，仍须把实际向量送到同一批中心，并证明实际正交推出这里的整数阈值。

```bash
python3 -B pursuits/mub6/experiments/tao-clique/export_wide_graph.py --lean-data /tmp/TaoWideGraphData.lean
cmp /tmp/TaoWideGraphData.lean QatlibOpenQuestions/OpenQuestions/MUB6/TaoWideGraphData.lean
```
