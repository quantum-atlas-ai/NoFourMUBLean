# NoFourMUBS 的 Lean 原件与复核入口

Cárdenes Wuttig 和 Tindall 在 2026 年 11 月 4 日的预印本中给出六维互无偏基三元组分类和任意四基排除。这里保存直接排除路线发布的 Lean 源码，并将上游矩阵类型展开到 OQ 可消费的字面命题。[论文](https://arxiv.org/abs/2611.06917v1) · [固定上游提交](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036)

| OQ 入口 | 核验对象 |
| --- | --- |
| [Model.lean](OQ/Model.lean) | 上游的 `FourMUBs` 量化四个以 `Fin 3 ⊕ Fin 3` 为下标的六阶酉矩阵；任意两组不同基的每个交叉矩阵元模方为 $1/6$。`fourMUBs_iff_fourMatrixBases` 通过定义相等连接展开式。 |
| [Global.lean](OQ/Global.lean) | `NoFourMUBs.OQ.noFourMatrixBases` 消费已发表的 `EdgeXFinal.no_four_mubs_seed`。调用者须给出具体 `SeedAtlas.EdgeX.EdgeAtlasCertificate`，其中包含边界转移、每球排除和 Tao、Fourier 等字段。[定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXFinal.lean) · [证书字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) |
| [TaoLabel.lean](OQ/TaoLabel.lean) | 以本仓重放得到的 155 组整数半径接入上游 `norm_ip_gt_of_inLabel`，消费同一标签内两条向量的连续内积界。[数据与验算](../../experiments/tao-clique/README.md) |
| [Fourier.lean](OQ/Fourier.lean) | `NoFourMUBs.OQ.noQuartetNearFourier` 消费 `X.no_quartet_near_F6_r0175`。对任意 Hadamard 矩阵 $H$，相位距离 `dph H ≤ 7/40` 时排除包含这对基的四基组。原件包括这一局部覆盖的生成数据和内核检查器，调用者无需再提供数值证书。[局部定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/X/Radius0175.lean) |

## 固定来源

[nofour-827b4837.tar.gz](nofour-827b4837.tar.gz) 保存上游 `lean/`、`kernel_atlas/` 两棵完整目录及根目录的 `LICENSE`、`CITATION.cff`、`README.md`、`PROOF.md`、`VERIFY.md`。共 321 个 Git 文件，其中 258 个是 Lean 源文件。许可证为 MIT，作者版权声明随归档保留。归档 SHA-256 为 `ebf6387fbc2698177843aeea53ef998a9e7da3f9abdf50ff20f3746f09832ba8`。从固定上游 Git 克隆逐字节复现的命令为：

```sh
git archive --format=tar 827b48379bf52fc0272654afe54f682f7eb77036 \
  LICENSE CITATION.cff README.md PROOF.md VERIFY.md lean kernel_atlas |
  gzip -n -9 > nofour-827b4837.tar.gz
```

上游锁定 `hadamard6_formal@57b03025ecbe259e474281f49e201ea7cb474e34`；该依赖的固定树中未见许可证文件。两个 Lake 入口均从原发布位置获取这个精确提交。全域 atlas 的数值输入和检查回执另见论文仓，本文归档的 `kernel_atlas/` 是 Fourier 邻域的形式化输入。OpenAI 的五基上界及早期核对沿用[既有来源包](../README.md)与[完整历史附件](../../attachments/README.md)。[Hadamard6 固定树](https://github.com/mateocardeneswuttig/all_hadamard_matrices_in_dimension_six/tree/57b03025ecbe259e474281f49e201ea7cb474e34) · [全域 atlas 输入](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas)

## 在隔离项目中复核

从 OQ 根运行下列命令。在已有临时目录下选择一个尚不存在的目标，工具校验归档 SHA 和 Git 提交后解包，放入 OQ 消费者与具体 Tao 半径定理。目标根是 OQ 的 Lean `v4.35.0` 移植项目，与 OQ 当前固定的 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 相同；另一次解包时加 `--native` 会在新目录根创建可由监督器识别的原锁项目（仅将库源目录向根投影）；原始 `lean/` 保留上游 `v4.33.0-rc2` 和 Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` 的原始 Lake 工程。

```sh
python3 -B pursuits/mub6/sources/no-four-mubs/materialize.py /tmp/mub6-replay
cd /tmp/mub6-replay
qatlib-env run -- lake build NoFourMUBs.OQ.Model
qatlib-env run -- lake build NoFourMUBs.OQ.Global
qatlib-env run -- lake build NoFourMUBs.OQ.Fourier
```

`Global` 和 `Fourier` 分开编译，分别拒绝其定理依赖的任何非标准公理。全域的条件性定理无需构建 Fourier 的大型生成数据；上游估计仅 Fourier 证书在 128 核节点可需 8 小时。可按机器条件选择其中一个目标。2026-12-01 已复核 Git 原件、源声明、锁和解包过程。OQ 4.35 全域和 Fourier 两条依赖闭包的内核重放仍待验证。本次固定提交的上游 CI 运行了基本构建和 Step 1 公理检查；`check_axioms.py --full` 才包含全域条件定理，Fourier 大证书另有专门构建。[上游 CI](https://github.com/JoeyT1994/NoFourMUBS/actions/runs/42026349223) · [上游检查脚本与完整检查范围](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/check_axioms.py) · [Fourier 证书资源说明](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/kernel_atlas)
