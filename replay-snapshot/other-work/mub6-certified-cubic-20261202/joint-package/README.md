# 在同一个 Lean 环境中连接两份最大数证明

`MUB6Joint.same_four_bases` 逐字连接上游的任意四个酉矩阵与 OQ 相同的矩阵模型。`MUB6Joint.greatest_three_of_atlas` 把上游四基排除交给 OQ 的最大元定理。它还需要一个 `EdgeAtlasCertificate` 参数，其构造进度见[全域证书重构](../../proof-plan.md#kernel-atlas)。该项目是显式调用的联合核验入口，上游原版使用另一 Lean 版本，只有移植工程与 OQ 都在同一 4.35 锁下构建后才能导入两侧模块。[上游端](../../sources/no-four-mubs/OQ/Global.lean) · [OQ 端](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasMaximum.lean)

从 OQ 仓根解包到配置的相对路径，再把联合核验工程放到仓根的构建缓存。解包只需执行一次，生成程序拒绝覆盖已有目录。两个路径依赖分别指向本检出和其 `.lake/mub6-upstream`；共同使用 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```bash
python3 -B pursuits/mub6/sources/no-four-mubs/materialize.py .lake/mub6-upstream
joint=.lake/mub6-joint/work/package
mkdir -p "$joint"
cp pursuits/mub6/formalization/joint/{lakefile.toml,lake-manifest.json,lean-toolchain,MUB6Joint.lean} "$joint"/
cd "$joint"
qatlib-env --project . run -- lake build MUB6Joint
```

Lake 已在 4.35.0 下解析本工程；锁中 12 个 Git 包逐一与两份源锁比对一致。联合消费文件的内核重建仍取决于整个上游 4.35 移植能否编译。上游原版、4.35 移植和本仓局部证明的检查结果分别记录在[研究 PR](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766)。
