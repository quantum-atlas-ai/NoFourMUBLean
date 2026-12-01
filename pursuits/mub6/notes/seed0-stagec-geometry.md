# 第 0 个 seed 的 Stage C 最末层

原 `stagec.stage_c` 在固定的 $P,U,r,n$ 上测试六阶平坦向量。四级细分 $M=12,24,48,96$ 的保留数依次是 8,634、6,413、7,224、21,277。末级构成 741 个标签，联合筛选后保留 33,988 条可能正交边和 109,716 条可能无偏边。作者的搜索经过 363,856 步判定无兼容双六团。这些整数来自本次重放；边关系与标签到连续相位的联系分别验证。[原程序与连续约束](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/atlas/stagec.py) · [原 Lean 证书各字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/StageC/Cert.lean)

[实际数据](seed0-stagec-geometry.json.gz)保存原索引、原半径的精确有理表示、每个末级格所属的标签、两张图的逐行位掩码与源程序的逐级摘要。压缩文件 SHA-256 为 `32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072`。终端中心坐标以 $1/192$ 周期为单位。对每对格中心与标签中心，将六维差向量逐坐标减去整数绕数，再减去公共平均相位。所得位移 $h$ 满足
$$
\|h\|_2^2 =
\frac{6\sum_i D_i^2-(\sum_i D_i)^2}{6\cdot192^2}.
$$
Lean 按 741 个真实标签逐一验证半径小于 $1/10$，并对其 21,277 个末级格分别证明平均调整后坐标和为零、具体绕数等式、以及 $\|h\|_2+\sqrt{29/6}/192\leq s$。这正是上游 `inLabel_of_wrap` 使用的几何保证。本仓监督运行实测 392.15 秒，峰值 RSS 2,598,724 KiB。[几何定理与公理审计](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCTerminalLabels.lean) · [上游标签定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/StageC/Cover.lean)

对完整输入域，`stageC_terminal_tree` 在原始的 `Fin 3 ⊕ Fin 3` 坐标上证明每个第一相位为零的真实点必落进一个宽 $1/96$ 的格子。相邻细分层的闭格包含关系与父格排除向子格的运输也在 Lean 中通过。完整 Stage C 还须证明被删去的格对实际 $P,U,r,n$ 的连续排除和两类删边的语义，并把这些语义与有限图证书接入同一个上游实例。[统一网格与排除运输](../../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCGrid.lean)

有限图的双团排除已由 Lean 核验。对每个标签 $a$，在它的可能无偏邻域 $U(a)$ 内，可能正交图 $O$ 的顶点可以用五个独立集覆盖。任意六个两两正交的不同标签因此没有共同无偏邻居，排除了上游要求的两组正交六团、跨组全部无偏的配置。741 个邻域共用 384 个独立集模板；全部 48 个分片及 `Fin 3 ⊕ Fin 3` 的严格消费者通过三标准公理审计。[位掩码、独立集与复核](seed0-stagec-no-two-cliques.md) · [原证书类型的可选联合消费者](../formalization/joint/MUB6Joint/Seed0Graph.lean)

从 OQ 仓根执行以下命令，`src` 指向已检出固定版本、保留原包依赖的 NoFourMUBS 目录。生成器也可用 `--start` 和 `--stop` 指定标签索引的半开区间。

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B pursuits/mub6/experiments/capture_stagec_seed.py "$src" .lake/seed0-stagec-geometry.json.gz
cmp .lake/seed0-stagec-geometry.json.gz pursuits/mub6/notes/seed0-stagec-geometry.json.gz
python3 -B pursuits/mub6/experiments/export_stagec_terminal.py .lake/Seed0Terminal.lean
qatlib-env run -- lake lean .lake/Seed0Terminal.lean
```
