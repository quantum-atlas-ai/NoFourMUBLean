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
- 全部 13,519 个 T0 的精确有理检查已完成，Lean 已核的记录还包括下文的两个相邻完整分片，范围按源帽去重统计。从全部上游球记录到 Lean 的统一读取、T1/T3 转移、覆盖与内部排除还要分别接入总定理。

## 从分片转移到区间全称

[分片导出器](../experiments/export_atlas_transfer_shard.py)读取同一份固定证书，以半开种子区间为分片边界，按源球顺序遍历各帽。每条证据登记源 seed、cap、transfer group、目标 seed 以及完整四维绕数。manifest 对源/目标的中心、框架、半径、定向以及原始 cap 与 group 整条记录作规范 JSON 哈希，并另存生成 Lean 源的 SHA-256。区间检查器从压缩输入重建条目顺序，核几何摘要与 Lean 文件字节，并拒绝遗漏和重叠的区间。原始 JSON 到 Lean 字面量的输入绑定由这些外部源检查承担。

每片使用同一 [Entry 模型](../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasAffineTransferShards.lean)。每个表项的实数转移定理与表项一起保存为子类型；`keys_eq` 在内核内断言实际键序列等于分片登记的完整字面序列，`all_entries` 则对属于该片的任意表项及其实帽上任意点给出转移界。`append_holds` 在同一类型上把任意两片的定理合为串联表的全称命题。对带原始框架的 `ChartedEntry`，`all_valid` 同时核源目标定向相同、两半径为正、真实绕数下每个框架列对齐以及该帽上的范数界。`ChartedEntry.target_interior` 从这组事实直接构造目标坐标 $u$：对满足帽条件的四维单位向量 $x$，它证明 $\sqrt{\sum_i u_i^2}< r_l$ 且 $c_l+M_l u=c_j+M_j(r_jx)+2\pi N$。这是上游 `SeedTargetHolds` 的 T0 数学字段。`append_valid` 合并相邻两片的完整几何证书。把它交给整图还需每个分片均完成内核核验、全部键域无遗漏，并将这些球的数值字段与其他证书使用的同一 `SeedBallCert` 实例对齐。

在 OQ 根目录生成相邻两片并核对其与原记录的绑定。输出目录可选为独立构建目录，供 Lake 按模块名引用。

```bash
cert=pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz
out=/tmp/mub6-t0-pilot
mkdir -p "$out"
for seed in 1127 1128; do
  python3 -B pursuits/mub6/experiments/export_atlas_transfer_shard.py "$cert" "$seed" "$((seed+1))" \
    --module "$out/Pilot$seed.lean" --manifest "$out/Pilot$seed.json"
done
python3 -B pursuits/mub6/experiments/export_atlas_transfer_shard.py "$cert" 1127 1129 \
  --check-partition "$out/Pilot1127.json" "$out/Pilot1128.json" --module-dir "$out"
```

2026-12-01，本机共享池以 Lean 4.35.0 和严格警告重放两个相邻完整分片及其合并定理。seed 1127 含 9 个 T0，seed 1128 含 3 个；合计 11 条零绕数和 1 条非零绕数。合并的范数定理 `allPilot` 和加强后的原始坐标与定向定理 `allPilotCharts` 均已分别用严格警告重放，均仅依赖三个标准公理。两片几何摘要、键序列和源文件哈希通过复核。负控删去区间、重复区间、漏掉一条帽、修改几何哈希或 Lean 文件哈希，五种情况均被拒绝。

在已加载通用引理和 Mathlib 后，从第一片开始到两片合并及公理检查完成，Lean 内单调时钟实测 18.533 秒；完整监督调用耗时 72.39 秒，外层 GNU time 记录峰值 RSS 1,478,872 KiB。该样本含 12 条，未据此推定全图的实际核耗时。连同上文独立核过的 seed 0 cap 0，本地累计覆盖 13 条不同源帽，剩余 13,506 条尚待全量内核重放。

同日扩大本地分片至半开区间 `[1120,1135)`，覆盖该区间全部 44 条 T0（43 条零绕数、1 条非零绕数）。生成的 Lean 文件 SHA-256 为 `ce305b32ddaf58c74196d1b226e7c9045316a461d0c1179c8737014ff5e34ff8`。严格警告模式下，`Shard1120to1135.all_valid` 和 `all_entries` 均只使用三个标准公理。该次计时已包括所有 44 行的目标物理框架证明：Lean 内部 101.950 秒，整个监督调用 297.76 秒，峰值 RSS 1,825,172 KiB。它覆盖前一对 pilot 区间；加上 seed 0 的 cap 0，本地共验证 45 条不同 T0。后续独立核验见下文。

最先出现的两条不同角点转移及其各自的连续包含条件见[首条 T1 与 T3 的证书重放](first-corner-transfers-20261201.md)。


在独立远端工作区，Lean 按正式模块名编译了接下来的两个 T0 分片。原编号区间 `[1135,1140)` 有 33 条，`[1140,1145)` 有 17 条。生成器验证两片恰好组成原表的连续区间，`all_valid` 和 `all_entries` 均通过公理白名单。与前述本地 45 条去重后为 **95/13,519** 条。该作业也编译了 Tao 后四层的四个二阶实际格。另一个独立目标 `AtlasMaximum` 在此次 2 GiB 设置下达到解释器内存上限，单独重试。[区间、源码和结果回执](t0-tao-named-modules-18618.json) · [远端作业](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18618)
