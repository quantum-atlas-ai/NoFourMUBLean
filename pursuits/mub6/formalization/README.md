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

## 切向矩阵的列范数与 Frobenius 范数

每条 seed 的 $36\times4$ 切向矩阵 $U$ 和两个范数阈值都来自固定的 NoFourMUBS 数据与 `seedcert.opnorm_up`。按作者的行序取出每一物理列的六行，再取全矩阵。对七个矩阵分别证明 $L^2I-U^\top U$ 的正定性即可控制任意实向量 $w$ 的像。这里的 $L$ 对六列使用作者取的共同上界 $t$，全矩阵使用 $\lambda_F$，便于后续以同一阈值接入阶段 C。[通用 Lean 定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TangentGramBounds.lean)

已从原检查程序取得所有 2,775 行的两个二进制有理上界，写入[精确阈值表](../notes/atlas-tangent-norm-bounds.json.gz)，压缩文件 SHA-256 为 `dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df`。采用共同正分母后，19,425 个 Gram 矩阵已逐一用整数 Schur 消元核对。Lean 证明每一步消元保持二次型的符号，继而证明任意 $w$ 上的实数列范数和 Frobenius 范数界。第 0 至 11 个实际 seed 的全部 84 个不等式已在本仓 Lean 4.35 内核计算通过，分片内部 26.481 秒。全表的外部整数检查与已实际通过的 Lean 分片分开计数。

从 OQ 仓根可以重放全表整数检查，并按半开索引区间生成 Lean 数据分片。第二条命令假定已创建输出目录。将分片放入已构建通用 `TangentGramBounds` 的环境，即可核验其中每条记录。

```bash
python3 -B pursuits/mub6/experiments/check_atlas_tangent_norms.py pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz
python3 -B pursuits/mub6/experiments/export_atlas_tangent_frames.py .lake/TangentSeed0.lean --start 0 --stop 1
qatlib-env run --no-prepare -- lake lean .lake/TangentSeed0.lean
```

## 冷工作区的单文件内核复核

正常的模块验收使用 `qatlib-env run -- lake build QatlibOpenQuestionsTests.MUB6AtlasMaximumRegression` 等具名目标。如果本机只有已锁定的 Qatlib 与 Mathlib 缓存，也可将指定消费者及其 OQ 源依赖按 import 顺序写入一个临时 Lean 文件，保留每份源文件的 SHA-256、数学声明和公理白名单，再用同一工具链直接核验。它给出这些声明的内核回执；各原模块独立 import 的构建结果另外记录。

```bash
python3 -B pursuits/mub6/formalization/assemble_kernel_check.py .lake/MUB6CompleteBasisCheck.lean verification/QatlibOpenQuestionsTests/MUB6AtlasMaximumRegression.lean
qatlib-env run --jobs 1 --lean-threads 1 --no-prepare -- lake --no-build lean .lake/MUB6CompleteBasisCheck.lean
```

### 两个依赖全量数值作业的下游消费者

[TaoSourceObstruction.lean](TaoSourceObstruction.lean) 读取后三级生成的 `TaoRefinedSuite.Terminal`，将任意六个平坦无偏向量逐个送入真实标签球，再排除正交六元组。[Seed0SourceLabelObstruction.lean](Seed0SourceLabelObstruction.lean) 读取 `Seed0PairRows.AllRows` 与全体着色证明，结论量化每列都在实际种子零标签球中的两组向量。生成模块的确切名字与源 SHA 在对应清单中。两份下游源的完整验收都要求实际导入生成模块，再运行严格公理检查。目前保留为待核接合点。[Tao 56 批](../notes/tao-original-refinements/README.md) · [种子零 35 批](../notes/seed0-physical-row-runs.md) · [具体着色输入](../notes/seed0-physical-coloring-verification.json)
