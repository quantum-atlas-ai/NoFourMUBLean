# 四相位 atlas 的球面覆盖

Cárdenes Wuttig–Tindall 的 `EdgeAtlasCertificate` 在每个图的边界上需要两类证据。第一类证明整个边界被列出的区域覆盖（`hcover`），第二类证明各区域中的点确实转入目标图的内部（`htransfer`）。上游在零基编号的 2,775 个 seed 球和 1 个 Fourier 边界球上合计使用 117,391 个球冠。归档保留了完整证书的原始字节；压缩包的 SHA-256 为 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`。顶层 `records=[]` 表示没有常规 full-matrix records；Tao 的零维记录以顶层 `tao` 字段单独给出，由上游检查器构造。[原始覆盖与转移字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) · [证书格式](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/FORMAT.md) · [完整证书](../sources/no-four-mubs/seed_atlas_certificate.json.gz) · [原始许可](../sources/no-four-mubs/seed-atlas-LICENSE)

## 四个原始 seed 的 Lean 证明

将球冠的整数法向量记为 $v$，精确 dyadic 高度记为 $h>0$。半径 $r>0$ 的球面上，冠的条件为 $hr\le v\cdot w$。如果点避开给定 seed 的全部冠，则它满足一组严格线性不等式。因此可以先用有理线性组合推导 $-b_i r\le w_i\le b_i r$。下表列出的证书均满足 $\sum b_i^2<1$，与 $\sum w_i^2=r^2$ 矛盾。这条证明只使用原始法向量和高度，不依赖上游输出的凸包面表。

| Seed | 冠数 | $100(b_0,b_1,b_2,b_3)$ | Lean 定理 |
| --- | ---: | --- | --- |
| 2747 | 6 | $(34,18,12,42)$ | `seed2747_covers` |
| 2762 | 5 | $(25,54,36,18)$ | `seed2762_covers` |
| 2763 | 6 | $(44,29,48,52)$ | `seed2763_covers` |
| 2772 | 5 | $(46,20,54,16)$ | `seed2772_covers` |

这些定理在 `QatlibOpenQuestions.MUB6.SeedAtlas` 命名空间对所有实数半径和所有实四维方向量化。`CoversSphere.exists_cap` 将使用者给出的 $\sqrt{\sum w_i^2}=r$（上游 `wnorm` 的定义）转为一个包含该点的原始球冠。提取脚本逐行比对 Lean 数据、上游二进制有理高度的精确分数、法向量和冠次序。每个冠所引用的目标图编号及转移不等式仍须使用原始记录验证。[定理与实际数据](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapBounds.lean) · [严格消费者](../../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasCapBoundsRegression.lean)

## 用超立方体的面检验密集球冠

对非零方向按绝对值最大的坐标归一化，得到 $[-1,1]^4$ 的八个面之一。把一个三维面分成八个 dyadic 子盒。若某个冠的锥 $\{y:h\|y\|_2\le v\cdot y\}$ 包含子盒的八个顶点，则由凸性也包含该盒。每个顶点具有整数齐次坐标 $a$，若 $h=p/q$，可用 $q(v\cdot a)\ge0$ 和 $q^2(v\cdot a)^2\ge p^2\sum a_i^2$ 精确检查。树的叶子记录冠编号，内部节点须有全部八个孩子。复核器根据另一套有理中点坐标重建全部叶顶点。Lean 中 `cap_on_box_of_vertices` 证明了从顶点到盒内所有实点的蕴含。树的读取、分割和逐顶点数字运算目前在 Python 中完成。[盒上蕴含](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapCone.lean) · [生成与复核脚本](../experiments/cover_seed_atlas_spheres.py)

在首四个 seed 上分别获得 3,396、4,810、2,318、3,473 个叶节点的完整树，最大细分深度依次为 10、11、8、7。相同程序也覆盖上表四个 seed。以下命令从仓根重放八个指定实例，`--write` 只保存成功实例，选中实例有未决盒时程序返回非零。该实验没有遍历其余 seed 或 Fourier 边界球。

```bash
python3 -B pursuits/mub6/experiments/check_seed_atlas_cap_rows.py
python3 -B pursuits/mub6/experiments/cover_seed_atlas_spheres.py --seed 0 1 2 3 2747 2762 2763 2772 --max-nodes 18000 --write /tmp/mub6-c2.json
python3 -B pursuits/mub6/experiments/cover_seed_atlas_spheres.py --verify /tmp/mub6-c2.json
```

完整 `EdgeAtlasCertificate` 还需要其余边界的核内证据、全部转移、各图的解析包络与 Stage C 排除、Fourier 图的图像及锚点、Tao 排除与最终组装。[上游末端定理](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXFinal.lean)
