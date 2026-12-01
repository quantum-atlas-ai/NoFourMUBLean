# 发布 Fourier 图在原点的锚点

固定 atlas 的唯一 Fourier 边球为 `chart = F6-012`，中心参数四维全零，`r = 0x1.0a3d70a3d70a4p-3`，每轴 16 格。发布核验器先尝试整球收缩，成功时直接取该分支的 Fourier 判定。发布回执对 edge 0 记载 `c1_boxes = 0`，并给出该整球的收缩界和 `fourier.ok = true`。[发布回执](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/arb_receipt.json) · [分支选择](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/certify_seed_atlas.py#L247-L284)

在 $w=0$ 时，整球相位是 $q_{ij}=((ij)\bmod 6)\pi/3$。其 31 个实方程包括 15 对不同行内积的实部、虚部，以及右上三阶块 $B$ 的签名虚部。重放从原程序抽取 114 个 Laurent 单项式的整指数与系数。每一行按六次单位根的余数归并后，实部可写为 $(a+b\sqrt3)/2$，31 行的 $a,b$ 都严格为零。与发布程序相同的 Arb 整球检查也通过。[复核程序](replay.py) · [系数、二次预测器和结果](origin.json) · [原整球方程](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/edge_wholeball.py#L40-L53)

后备格程序 `f6_in_edge` 使用两个七维 Krawczyk 包含盒。原点同时位于 16 个闭格，字典序第一个格的四个下标都是 7。该格的局部坐标是 $(r/16,r/16,r/16,r/16)$。对原函数所生成的两个预测器，逐项保存常数、四个一次与十个二次二进制有理系数。七个水平预测分量在原点的绝对值最大约 $5.55513\times10^{-7}$，七个竖直分量最大约 $3.99043\times10^{-7}$，两侧唯一性包含半径均为 `0x1.47ae147ae147bp-7`。14 次严格包含用原浮点数的精确二进制分数核算。预测器依赖数值线性代数库；回执保存本次实际使用的版本与系数。[格程序及唯一性检验](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/edgecert.py#L1030-L1046)

用 `QuadraticAlgebra ℤ (-1) 1` 搬运到实际复相位 $ζ=\exp(iπ/3)$，可直接证明 $B$ 的积和式为 1，行列式为 $1-2ζ$，因而 $Ψ(B)=-3$。水平和竖直三对行的复 Gram 残差都为零，右下块满足 $D=-(CE^*)(B^*)^{-1}$。取行排列 $(0,3,2,5,4,1)$、列排列 $(0,3,4,1,2,5)$，标准 Fourier 表变为原库的 affine-Fourier 表。

整球原点的正规变量是 $z∈ℝ^{22}$，相位阵为 $q_0+Xz$，实际收缩方程是 $YΦ=0$，其中 $Φ$ 有 31 个实分量。原点 $z=0$ 的 $Φ$ 精确为零，因此对任意线性预条件器 $Y$ 也是解。对源码使用的半径 $τ$，若已给出其球内解的唯一性和边图选中的投影解，这个解必须为零，于是恢复 Fourier 矩阵。在发布的 Lean 模型中以 $w=0$ 消费原版 `fourier_of_edge`。将存储的收缩数据转成 `EdgeBallCert.Q` 的语义图及唯一性证明，仍是实例化该字段的输入。[复相位、块拼接及投影唯一性](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOrigin.lean) · [原锁锚点消费者](../../sources/no-four-mubs/OQ/FourierAnchorAtZero.lean) · [原整球展开](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/edge_wholeball.py)

整数表同时保存 31 组系数以及两套预测器的全部 210 个二进制有理系数，以共同的二次幂分母表述。该表的 31 项零值、14 项严格包含及全部预测绝对值小于百万分之一，已在 Lean 4.35 普通资源预算下分别通过内核。三条定理均只用 `propext` 和 `Quot.sound`。[生成的 Lean 输入与检查](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOriginData.lean)

从本目录运行以下命令。第一个参数是处于固定提交、证书及数学代码保持原件的 NoFourMUBS 检出。NumPy、SciPy、python-flint 的版本在回执的 `versions` 字段中。图数据分析另使用 SymPy 1.14.0 和 mpmath 1.3.0。本机第二次从原件重放所得 JSON 与生成的 Lean 表均逐字节一致。第二条命令从本次确认的输入重新生成 Lean 整数表。

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B replay.py /path/to/NoFourMUBS /tmp/fourier-origin.json
python -B render_lean.py origin.json /tmp/FourierAnchorOriginData.lean
cmp /tmp/FourierAnchorOriginData.lean ../../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOriginData.lean
```

4.35 已分别对两个完整 Lean 文件执行严格检查，两个进程均退出 0。复几何文件对 31 个实际方程、22 维投影唯一性、右下块迫定公式及 affine 表重排逐一通过公理白名单；四条具名结果均只列出 `propext`、`Classical.choice`、`Quot.sound`。原锁同一源数据的 `CoveredMatrix` 适配由独立具名作业核验。[4.35 源码与日志指纹、最终退出码](verification.json)
