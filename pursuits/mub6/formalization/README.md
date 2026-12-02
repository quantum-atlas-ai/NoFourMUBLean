# 六维种子图的坐标框架与切向范数证书

固定论文源码的 [2,775 个原始种子](../sources/no-four-mubs/seed_atlas_certificate.json.gz)各含一个实数上 (4\times4) 的坐标框架。程序从原十六进制字段逐项重建二进制有理数，取共同分母后由 Lean 检查每个整数行列式，进而证明实数行列式为单位。数据生成版的 SHA-256 为 `721b9c30869c82f4d97490674a9a911de922c107814f6b37a73e2622b7a5091e`。 [回放基座](AtlasFrameCheck.lean) · [完整 Lean 源](AtlasSeedFrames.lean.gz) · [生成程序](../experiments/export_atlas_frame_determinants.py)

从 OQ 仓根重现全部坐标框架。

```bash
mkdir -p .lake/mub6-replay
gzip -dc pursuits/mub6/formalization/AtlasSeedFrames.lean.gz > .lake/mub6-replay/archived.lean
python3 -B pursuits/mub6/experiments/export_atlas_frame_determinants.py .lake/mub6-replay/frames.lean
cmp .lake/mub6-replay/archived.lean .lake/mub6-replay/frames.lean
qatlib-env run --no-prepare --jobs 1 --lean-threads 1 --stage-timeout 720 --module-timeout 650 -- lake --no-build lean .lake/mub6-replay/frames.lean
```

[切向范数精确阈值表](../notes/atlas-tangent-norm-bounds.json.gz)覆盖每个种子的六个物理列和全矩阵。整数镜像全部 19,425 个 Gram 间隙已逐个复核。首十二个种子的 84 个实际不等式另由 Lean 端到端检查，实向量上的结论使用同一有理阈值。 [批量整数重算](../experiments/check_atlas_tangent_norms.py) · [通用 Lean 定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TangentGramBounds.lean) · [首十二个种子的严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6AtlasTangentFramesRegression.lean)

以上证书对应 [#1766 固定来源](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cd5db8fd2e8320ae4b9f67730938f47196cea39f)。每个种子的连续解图存在性、图间转移及排除下游仍需各自的原条件。
