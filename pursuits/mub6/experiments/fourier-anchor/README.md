# 发布 Fourier 图在原点的锚点

固定 atlas 的唯一 Fourier 边球为 `chart = F6-012`，中心参数四维全零，`r = 0x1.0a3d70a3d70a4p-3`，每轴 16 格。发布核验器先尝试整球收缩，成功时直接取该分支的 Fourier 判定。发布回执对 edge 0 记载 `c1_boxes = 0`，并给出该整球的收缩界和 `fourier.ok = true`。[发布回执](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/results/arb_receipt.json) · [分支选择](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/certify_seed_atlas.py)

在 $w=0$ 时，整球相位是 $q_{ij}=((ij)\bmod 6)\pi/3$。其 31 个实方程包括 15 对不同行内积的实部、虚部，以及右上三阶块 $B$ 的签名虚部。重放从原程序抽取 114 个 Laurent 单项式的整指数与系数。每一行按六次单位根的余数归并后，实部可写为 $(a+b\sqrt3)/2$，31 行的 $a,b$ 都严格为零。与发布程序相同的 Arb 整球检查也通过。[复核程序](replay.py) · [系数、二次预测器和结果](origin.json) · [原整球方程](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/edge_wholeball.py)

后备格程序 `f6_in_edge` 使用两个七维 Krawczyk 包含盒。原点同时位于 16 个闭格，字典序第一个格的四个下标都是 7。该格的局部坐标是 $(r/16,r/16,r/16,r/16)$。对原函数所生成的两个预测器，逐项保存常数、四个一次与十个二次二进制有理系数。七个水平预测分量在原点的绝对值最大约 $5.55513\times10^{-7}$，七个竖直分量最大约 $3.99043\times10^{-7}$，两侧唯一性包含半径均为 `0x1.47ae147ae147bp-7`。14 次严格包含用原浮点数的精确二进制分数核算。预测器依赖数值线性代数库；回执保存本次实际使用的版本与系数。[格程序及唯一性检验](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/edgecert.py)

整数表同时保存 31 组系数以及两套预测器的全部 210 个二进制有理系数，以共同的二次幂分母表述。[生成的 Lean 输入与检查](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOriginData.lean)

从本目录运行以下命令。第一个参数是处于固定提交、证书及数学代码保持原件的 NoFourMUBS 检出。Python 依赖版本在回执的 `versions` 字段中。第二条命令从本次确认的输入重新生成 Lean 整数表。

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B replay.py /path/to/NoFourMUBS /tmp/fourier-origin.json
python -B render_lean.py origin.json /tmp/FourierAnchorOriginData.lean
cmp /tmp/FourierAnchorOriginData.lean ../../../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierAnchorOriginData.lean
```
