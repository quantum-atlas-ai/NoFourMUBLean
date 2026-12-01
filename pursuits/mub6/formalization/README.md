# 2,775 个相位坐标框架的非奇异性

Cárdenes Wuttig–Tindall 的 `SeedBallCert.hMth` 要求 seed 图的四维坐标框架 `Mth` 在实数上可逆。原始全域证书依次存放 2,775 个 seed，每个含 16 个按行排列的二进制有理数。这里保留了 Lean 内核验证过的全部框架，及从上游输入再生成同一证明的程序。[上游字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean#L92-L114) · [原始证书](../sources/no-four-mubs/seed_atlas_certificate.json.gz)

程序逐位解析十六进制尾数和二进制指数，逐项验证公共分母表示还原原数。Lean 以整数余子式展开检验行列式非零，使用行列式在整数嵌入实数及标量乘法下的定理获得实框架可逆性。`actual_frame_count` 检查个数，`actual_frame_isUnit_det` 量化生成列表中的每个框架。具体计算使用 `decide +kernel`。[通用定理](AtlasFrameCheck.lean) · [生成程序](../experiments/export_atlas_frame_determinants.py) · [完整独立 Lean 文件（gzip）](AtlasSeedFrames.lean.gz)

从 OQ 仓根执行以下命令可独立比较录入稿和从证书重新生成的文件，再以本仓锁核验。

```bash
mkdir -p .lake/mub6-replay
gzip -dc pursuits/mub6/formalization/AtlasSeedFrames.lean.gz > .lake/mub6-replay/archived.lean
python3 -B pursuits/mub6/experiments/export_atlas_frame_determinants.py .lake/mub6-replay/frames.lean
cmp .lake/mub6-replay/archived.lean .lake/mub6-replay/frames.lean
qatlib-env run --jobs 1 --lean-threads 1 --no-prepare -- lake --no-build lean .lake/mub6-replay/frames.lean
```

2026-12-01 在 OQ 的 Lean 4.35.0、Mathlib `56a00585` 上完整运行通过，包含资源监督的墙时 5 分 25 秒。输入压缩证书 SHA-256 为 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`，生成的 982,885 字节 Lean 文件 SHA-256 为 `721b9c30869c82f4d97490674a9a911de922c107814f6b37a73e2622b7a5091e`。从每个图上的参数包络到第四组基不存在的其余步骤见[当前数学快照](../proof-plan.md#kernel-atlas)。
