# NoFourMUBS 的 Lean 原件与复核入口

Cárdenes Wuttig 和 Tindall 在 2026 年 11 月 4 日的预印本中给出六维互无偏基三元组分类和任意四基排除。这里保存直接排除路线发布的 Lean 源码，并将上游矩阵类型展开到 OQ 可消费的字面命题。[论文](https://arxiv.org/abs/2611.06917v1) · [固定上游提交](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036)

| OQ 入口 | 核验对象 |
| --- | --- |
| [Model.lean](OQ/Model.lean) | 上游的 `FourMUBs` 量化四个以 `Fin 3 ⊕ Fin 3` 为下标的六阶酉矩阵；任意两组不同基的每个交叉矩阵元模方为 $1/6$。`fourMUBs_iff_fourMatrixBases` 通过定义相等连接展开式。 |
| [Global.lean](OQ/Global.lean) | `NoFourMUBs.OQ.noFourMatrixBases` 消费已发表的 `EdgeXFinal.no_four_mubs_seed`。调用者须给出具体 `SeedAtlas.EdgeX.EdgeAtlasCertificate`，其中包含边界转移、每球排除和 Tao、Fourier 等字段。[定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXFinal.lean) · [证书字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) |
| [RecordFree.lean](OQ/RecordFree.lean) | 按发布数据的 2775 个 seed、0 个一般 record、1 个 edge 消费原版全域覆盖引理。调用者提供 seed/edge 球及边界转移、Fourier 锚点和独立的 Tao 排除。见下节。 |
| [TaoLabel.lean](OQ/TaoLabel.lean) | 以本仓重放得到的 155 组整数半径接入上游 `norm_ip_gt_of_inLabel`，消费同一标签内两条向量的连续内积界。[数据与验算](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/tao-clique/README.md) |
| [TaoOrbit.lean](OQ/TaoOrbit.lean) | 从标准 Tao 矩阵的 155 个具体中心和半径出发，证明全候选覆盖及不同标签正交边语义足以排除整个 Tao 轨道。用原版共轭及 Hadamard 等价不变性处理另一单位根和等价代表。 |
| [FourierAnchorAtZero.lean](OQ/FourierAnchorAtZero.lean) | 将整球锚点的 31 项原点方程、22 维正规根唯一性和原 affine-Fourier 等价类接到 `EdgeX.fourier_of_edge`。[发布数据及核验范围](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/fourier-anchor/README.md) |
| [Fourier.lean](OQ/Fourier.lean) | `NoFourMUBs.OQ.noQuartetNearFourier` 消费 `X.no_quartet_near_F6_r0175`。对任意 Hadamard 矩阵 $H$，相位距离 `dph H ≤ 7/40` 时排除包含这对基的四基组。原件包括这一局部覆盖的生成数据和内核检查器，调用者无需再提供数值证书。[局部定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/X/Radius0175.lean) |

## 发布数据如何接入全域定理

发布的压缩 JSON 中，`seeds` 长 2775，`records` 为空，`edge` 长 1，`tao` 单独保存两个半径。原版 `EdgeAtlasCertificate.tao` 要求每个本原三次单位根对应的 Tao 矩阵与某个完整 record 内的矩阵等价。`InAtlas` 的首个存在量词遍历 record 下标。取一个已知本原三次单位根，空下标类型上无法构造这个见证，见 `noRecords_cannot_supply_tao_field`。[固定数据文件](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/seed_atlas_certificate.json.gz) · [原始结构](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean)

`noFourMatrixBases_of_recordFreeAtlas` 取空 record 族，使用原版的紧性、内部开性与边界转移引理建立覆盖集合的开闭性。Fourier 边球提供锚点，`coverage_of_matched_density` 给出所有非 Tao 等价类的覆盖。Tao 单独通过 `∀ H, IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H` 接入原始四基排除定理。要得到无条件结论，仍须从实际数据构造每个语义球、全部边界转移和锚点，并证明连续 Tao 排除。[OQ 源码](OQ/RecordFree.lean) · [原版覆盖定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/Step2/FourierAnchor.lean)

## 固定来源

[nofour-827b4837.tar.gz](nofour-827b4837.tar.gz) 保存上游 `lean/`、`kernel_atlas/` 两棵完整目录及根目录的 `LICENSE`、`CITATION.cff`、`README.md`、`PROOF.md`、`VERIFY.md`。共 321 个 Git 文件，其中 258 个是 Lean 源文件。许可证为 MIT，作者版权声明随归档保留。归档 SHA-256 为 `ebf6387fbc2698177843aeea53ef998a9e7da3f9abdf50ff20f3746f09832ba8`。从固定上游 Git 克隆逐字节复现的命令为：

```sh
git archive --format=tar 827b48379bf52fc0272654afe54f682f7eb77036 \
  LICENSE CITATION.cff README.md PROOF.md VERIFY.md lean kernel_atlas |
  gzip -n -9 > nofour-827b4837.tar.gz
```

上游锁定 `hadamard6_formal@57b03025ecbe259e474281f49e201ea7cb474e34`；该依赖的固定树中未见许可证文件。两个 Lake 入口均从原发布位置获取这个精确提交。全域 atlas 的数值输入和检查回执另见论文仓，本文归档的 `kernel_atlas/` 是 Fourier 邻域的形式化输入。OpenAI 的五基上界及早期核对沿用[既有来源包](../README.md)与[完整历史附件](../../attachments/README.md)。[Hadamard6 固定树](https://github.com/mateocardeneswuttig/all_hadamard_matrices_in_dimension_six/tree/57b03025ecbe259e474281f49e201ea7cb474e34) · [全域 atlas 输入](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas)

## 在隔离项目中复核

从 OQ 根运行下列命令。在已有临时目录下选择一个尚不存在的目标，工具校验归档 SHA 和 Git 提交后解包，放入 OQ 消费者与具体 Tao 半径定理。目标根是 OQ 的 Lean `v4.35.0` 移植项目，与 OQ 当前固定的 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 相同；另一次解包时加 `--native` 会在新目录根创建可由监督器识别的原锁项目（保留原依赖与源码，将库源目录投影到项目根，并登记 OQ 图数据和消费者）；原锁模式的 `lean/` 保留上游 `v4.33.0-rc2` 和 Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` 的原始工程。4.35 模式另应用[证明兼容补丁](port-435/proofs.patch)以适配多元多项式系数接口。 独立的 [重放源文件](replay-support)包含原锁已验的完整基模型和 Tao 数据，以及 Fourier 适配的候选输入。

```sh
python3 -B pursuits/mub6/sources/no-four-mubs/materialize.py --native /tmp/mub6-replay
cd /tmp/mub6-replay
qatlib-env run -- lake build NoFourMUBs.OQ.Model
qatlib-env run -- lake build NoFourMUBs.OQ.Global
qatlib-env run --no-prepare -- lake env lean lean/NoFourMUBs/OQ/Global.lean
qatlib-env run --no-prepare -- lake env leanchecker --fresh NoFourMUBs.OQ.Global
qatlib-env run -- lake build NoFourMUBs.OQ.RecordFreeMaximum NoFourMUBs.OQ.TaoOrbit
qatlib-env run --no-prepare -- lake env leanchecker --fresh NoFourMUBs.OQ.RecordFreeMaximum
qatlib-env run -- lake build NoFourMUBs.OQ.Fourier
```

`Global` 和 `Fourier` 分开编译，分别拒绝其定理依赖的任何非标准公理。全域的条件性定理无需构建 Fourier 的大型生成数据；上游估计仅 Fourier 证书在 128 核节点可需 8 小时。可按机器条件选择其中一个目标。OQ 4.35 对原版全域闭包的移植以及 Fourier 大证书的本地重放仍待验证。本次固定提交的上游 CI 运行了基本构建和 Step 1 公理检查；`check_axioms.py --full` 才包含全域条件定理，Fourier 大证书另有专门构建。[上游 CI](https://github.com/JoeyT1994/NoFourMUBS/actions/runs/42026349223) · [上游检查脚本与完整检查范围](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/check_axioms.py) · [Fourier 证书资源说明](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/kernel_atlas)


## 原锁内核核验记录

2026-12-01 使用独立安装的官方 Linux Lean `v4.33.0-rc2`，发行包 SHA-256 为 `48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c`。[Lean 发行版](https://github.com/leanprover/lean4/releases/tag/v4.33.0-rc2)

在上游原始 Mathlib 与 Hadamard6 锁下，由 `qatlib-env` 监督，以单作业和 8 GiB 总内存重建了 `NoFourMUBs.OQ.Global`。从固定源重建了 56 个 Hadamard6、5 个 Step1 和 126 个 NoFourMUBs 模块，最后一项包含两个 OQ 消费者，共 187 个。Lake 报告 8884 个作业成功，其中包括复用的锁定 Mathlib 缓存。在具名构建和随后的独立 `lake env lean lean/NoFourMUBs/OQ/Global.lean` 两次检查中，两条定理逐一运行 `#print axioms` 和公理白名单检查，均只列出 `propext`、`Classical.choice`、`Quot.sound`。独立读取的严格消费者 SHA-256 为 `fb045d373e316fae7536a243c0f9e036fc4ba01ee1388d9812053bb536f5fe1d`。[原定理与严格消费者](OQ/Global.lean)

官方 `leanchecker --fresh NoFourMUBs.OQ.Global` 随后从空内核环境重放该模块及整个导入图的逻辑声明。监督命令实际退出码为 0。systemd 记录运行历时 2 小时 5 分 20 秒，占用 1 小时 15 分 43.476 秒 CPU；cgroup 峰值正好达到 8 GiB，OOM-kill 为 0。原始输出和资源日志保留在本地，收据给出其 SHA-256、可复现的命令和两个被审模块的对象指纹。[机器可读核验收据](native-global-verification.json) · [此版本官方核验器](https://github.com/leanprover/lean4/blob/v4.33.0-rc2/src/LeanChecker.lean)

原定理 `NoFourMUBs.EdgeXFinal.no_four_mubs_seed` 接受一份 `EdgeAtlasCertificate` 推出 `¬ FourMUBs`；OQ 的 `NoFourMUBs.OQ.noFourMatrixBases` 将同一结论展开到任意四个六阶酉矩阵。此次记录覆盖这两条条件定理。真实 atlas 的语义证书实例仍需构造。

## 原锁中直接表述最大数的消费者

`OQ/Greatest.lean` 在同一环境中用一份 `EdgeAtlasCertificate` 证明 $3$ 是相互无偏酉基的可达组数的最大元。这里的坐标类型与论文一样，都是两个三元集合之和。下界由三组明确的酉矩阵给出，任意更大家族通过限制到四组基得到矛盾。这一消费者的源文件已就绪，原版 Lean 4.33 的具名构建另记实际回执。[确切最大元](OQ/Greatest.lean) · [显式三基与上界接合](OQ/ThreeMatrixBases.lean)

为在原版 4.33 Mathlib 上独立重放下界，随材料附上 OQ 锁定 Public Qatlib 的原始 `MUBProductBases.lean`，含原许可头。该文件 SHA-256 为 `725a5ef0204b10ced683d1550f0af9c7eb25f0ee45c28461a99d4501f04ad0d7`。还原脚本从中逐字提取两个未归一化矩阵 $H,K$ 和五个 Gram、单项模方及相对模方定理，用 Mathlib 导入和本消费者的命名空间包裹。生成文件 SHA-256 为 `5284c80be992e222e24d569195780f83a6f7d1957e7df8599ad4afdc40d140aa`。在 4.35 的固定 Mathlib 中，这段原始数值证明已经独立核验。另一次直接导入公开 Qatlib 的检查验证了三矩阵见证以及 `greatest_three_of_no_four` 的所有量词。[锁定的 Public 源文件](https://github.com/quantum-atlas-ai/qatlib/blob/4e8ad0ff0c86d3f869146d488f93ab1a3eec961f/Qatlib/Concepts/UnbiasedBases/ThreeBasis/MUBProductBases.lean) · [离线原件](qatlib-product-bases.lean.gz)

同一材料还含 `greatest_complete_three_of_certificate`，其结论直接量化 $\mathbb C^6$ 的 Mathlib 完整复正交基、所有不同的基对与全部向量重叠。还原脚本逐字复用本仓五个只依赖 Mathlib 的坐标与酉矩阵模块。4.35 预检分别核过物理模型与两块矩阵模型的双向等价，以及由矩阵最大元得到完整基最大元的最终应用。上述消费者正在相同 4.33 原锁的构建队列中。[真正正交基的原锁消费者](OQ/OrthonormalMaximum.lean)


`OQ/RecordFreeMaximum.lean` 收录原始 JSON 布局对应的最大数消费者。它取 seed 与 Fourier 边界图的语义对象、各自的转移覆盖、Fourier 锚点和单独的 Tao 排除，结论直接量化所有六维复正交基。这样可以逐项接收真实零条 full records 的数据。原锁构建与其他三个消费者共用串行预算。[空记录布局最大元](OQ/RecordFreeMaximum.lean)

原锁随后编译了显式三基及最大元接口。`greatest_three_of_certificate` 给出矩阵基族基数的 `IsGreatest … 3`，`greatest_complete_three_of_certificate` 对任意有限族的完整六维复正交基给出同一最大元；两者的唯一参数是原版 `EdgeAtlasCertificate`。按发布空 record 布局建立的 `noFourMatrixBases_of_recordFreeAtlas` 和 `greatest_complete_three_of_recordFreeAtlas` 也分别完成了具名内核编译与三公理审计。构造这个版本的数值输入仍须提供语义 seed/edge 球、两类覆盖、Fourier 锚点及整个 Tao 轨道的独立排除。[四个模块、精确量词与公理的收据](native-maxima-verification.json)

最后一次原锁命名构建同时核验 `RecordFreeMaximum` 和 `TaoOrbit`，Lake 的 8901 个作业成功，实际退出码为 0。Tao 消费者把 155 个具体中心、半径和有限图用于标准矩阵；对覆盖所有共同无偏向量及不同标签间正交边的几何语义，仍保留显式前提。`taoExcluded_of_standard` 把标准矩阵的排除搬到整个 Tao 轨道，两条定理均通过三公理检查。[Tao 定理签名、编译对象和成功回执](native-tao-verification.json)

空 record 的球族允许任意有限 seed 下标和 edge 下标，另以 2775 和 1 的实际规模作严格示例。导出最大数时仍须对这两族提交真实的语义证书。

单独从空内核环境重放更大的 `NoFourMUBs.OQ.RecordFreeMaximum` 时，首次运行由监督器在实际子进程时限 10751.422 秒后终止，退出码 124。该次 systemd 记录占用 1 小时 3 分 16.461 秒 CPU，cgroup 峰值约 7.11 GiB，OOM-kill 为 0。核验器映射了 10686 个 .olean 与 10488 对 server/private 段。此轮没有产出最大元完整重放通过的回执。具名编译、公理审计和原版 `Global` 空环境重放的独立结果见上文。[最大元首次空环境复验回执](native-recordfree-fresh-verification.json)

在独立磁盘上复验同一原锁、同一对象时，官方 `leanchecker --fresh NoFourMUBs.OQ.RecordFreeMaximum` 从空内核环境重放了该根和整个导入图，监督命令实际退出码为 0。这次覆盖原版证书最大元、发布空 record 最大元、显式三基以及任意完整六维复正交基的双向建模。单核 cgroup 的实际运行时间为 1 小时 9 分 3 秒，消耗 1 小时 7 分 56.823 秒 CPU，内存峰值为 8 GiB，OOM-kill 为 0。此前复制到新盘的 52651 个文件逐项 SHA-256 一致，运行时额外观测到的三个逻辑段也与原文件一致。原版最大元仍需完整 `EdgeAtlasCertificate`，空 record 最大元仍需真实 seed/edge 及其边界覆盖、Fourier 锚点和独立 Tao 排除。[完整空内核回执、输入指纹和 Git 根](native-recordfree-fresh-retry-verification.json)

### 发布的 Fourier 边图和 SC175 的精确半径

活跃证书仅有一个 `F6-012` 边图，`exclusion="X"`。其中 `x_radius=0x1.6666666666666p-3` 的精确值是 $3152519739159347/18014398509481984$，比 SC175 相位定理的 $7/40$ 小 $1/90071992547409920$。两种 Fourier 相位编号分别将第二个三元组的第 $j$ 项写成 $j+3$ 和 $3+j$，内核已核对所有相位相等。在零整数绕数、水平投影固定给定位移时，较大半径的相位定理可以直接用于该真实记录。半径、相位公式与零绕数等式已在 OQ 4.35 连同严格消费者从源重放，168.84 秒、峰值 RSS 1,303,220 KiB。[输入与上游源指纹](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/check_fourier_edge_radius.py) · [半径传递定理](replay-support/Certificates/FourierAtlasRadius.lean) · [原锁的 XExclusion 字段适配](OQ/FourierRadius.lean)

`OQ/Fourier.lean` 中的 `publishedEdgeX` 使用固定上游 `X.no_quartet_near_F6_r0175_phase`，后者导入原作者的 `KernelAtlas.X.SC175.core`。完整 SC175 数据模块的当次重建回执仍待取得。边图在零参数处包含 Fourier 矩阵的锚点另有整球原点检查。[上游数值定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/X/Radius0175.lean) · [原点回执](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/fourier-anchor/origin.json)

4.33 的半径适配与原点 `CoveredMatrix` 适配共用一个原版具名构建，已核对两种 materialize 输出均包含两份原始源与配套的 Mathlib 模块。该运行固定 24 份输入，构建目标及源码摘要见[登记记录](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/notes/fourier-edge-radius.json)与[原锁作业 #18774](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18774)。

原工具链包已从 286,972,864 字节处续传，随后完整验证并安装了全部 574,905,502 字节。原 Fourier 与指定完成消费者的具名检查共用一次原 Mathlib 缓存恢复，各有独立来源清单。[两个适配的范围与回执](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/notes/fourier-edge-radius.json) · [同一原锁的联合具名核验](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18909)
