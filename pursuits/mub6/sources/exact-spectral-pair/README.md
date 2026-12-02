# Fourier 与 Tao 谱矩阵对的有限向量表

lambda-alpha-labs 的 MUB-6 发布了一份独立的 Lean 有限核验。固定提交 `5ea55e8d930e2e1f673983f0d934bfb66404a84b`、子树 `lean4/` 的 Git tree `e20675dc9dee4cdc12ce90770c96a89eaecab5e6`。该版本的 Git 树和 README 中未找到软件许可证，以下入口从原仓按 SHA 获取。原包使用 Lean 4.34.0-rc2，本目录提供 OQ 4.35 的隔离 Lake 布局与独立消费者。[固定源码](https://github.com/lambda-alpha-labs/MUB-6/tree/5ea55e8d930e2e1f673983f0d934bfb66404a84b/lean4) · [源作者说明](https://github.com/lambda-alpha-labs/MUB-6/blob/5ea55e8d930e2e1f673983f0d934bfb66404a84b/README.md#trust-boundary)

- **Tao 对。** 在自定义精确系数环内，`s6_all_unbiased` 检查 90 个向量的共同无偏条件，`s6_no_ortho_exact` 对 $90^2$ 个有序指标进行算术判定。`s6_no_orthogonal_pair_exact` 给出两个不同指标的精确向量不正交。把这一点用于排除任意第三组基，还需要将该系数环解释到复数、证明这 90 个向量穷尽所有相位归一化后的解，并对应 Tao 的矩阵代表。文献来源是 Brierley–Weigert 的代数计算。[Lean 坐标定理](https://github.com/lambda-alpha-labs/MUB-6/blob/5ea55e8d930e2e1f673983f0d934bfb66404a84b/lean4/MUB6/Algebra.lean) · [Brierley–Weigert](https://doi.org/10.1103/PhysRevA.79.052316)
- **Fourier 对。** 源包列出 48 个候选向量、16 组六向量基。Lean 的 `f6_bases_valid` 与 `f6_no_mub_pair` 消费提供的有限图并验证给定基之间没有符合无偏关系的一对。这个 Fourier 图的生成使用数值误差界，源包将候选列表的完备性作为外部文献输入。[有限图定理](https://github.com/lambda-alpha-labs/MUB-6/blob/5ea55e8d930e2e1f673983f0d934bfb66404a84b/lean4/MUB6/MasterProof.lean)
- [本仓复现的 155 标签图](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/tao-clique/README.md) 用区间覆盖中的候选相位区域作顶点。它的 70 条边表示区间检验仍容许正交；精确 90 向量表逐对计算得到零条正交边。顶点的定义与覆盖真实解所需的证明分别保存。

## 核验

从 OQ 仓根运行。目标路径须为尚未存在的目录。Git 的两个断言同时固定了版本和全部 Lean 输入。复制到临时克隆根的四个文件均来自本 OQ 目录，原始 `lean4/` 仍采用作者提交中的字节。

```sh
inputs=pursuits/mub6/sources/exact-spectral-pair
target=/tmp/oq-spectral-pair-replay
git clone --no-checkout https://github.com/lambda-alpha-labs/MUB-6.git "$target"
git -C "$target" checkout --detach 5ea55e8d930e2e1f673983f0d934bfb66404a84b
test "$(git -C "$target" rev-parse HEAD:lean4)" = e20675dc9dee4cdc12ce90770c96a89eaecab5e6
cp "$inputs"/lakefile.toml "$inputs"/lake-manifest.json "$inputs"/lean-toolchain "$inputs"/OQSpectralAudit.lean "$target"/
cd "$target"
qatlib-env run --jobs 1 --lean-threads 1 --no-prepare -- lake build MUB6.MasterProof
qatlib-env run --jobs 1 --lean-threads 1 --no-prepare -- lake --no-build lean OQSpectralAudit.lean
```

2026-12-01 在精确 Git 子树上用 Lean 4.35.0 实际构建 `MUB6.MasterProof` 及其依赖，随后运行[严格消费者](OQSpectralAudit.lean)，上述有限结论的传递公理均在 `propext`、`Classical.choice`、`Quot.sound` 白名单内。该目标的核心依赖无 Mathlib；单独的 `Eisenstein.lean` 使用 Mathlib，未进入此核验。
