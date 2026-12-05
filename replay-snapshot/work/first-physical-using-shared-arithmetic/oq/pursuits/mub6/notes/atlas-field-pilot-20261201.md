# MUB6 编号 0 种子的整椭球相位包络

本轮使用上游种子 0 的原椭球 $\theta=\theta_0+M_{th}w$，其中 $\|w\|_2\le r=3602879701896397/36028797018963968$。原相位半径为 $n=5560695046782241/576460752303423488$。用有理二次预测器与真实正规左逆，得到整椭球上的严格相位上界 $0.008899<n$。有限数值不等式由 Python 有理算术重放。Lean 源文件给出标量认证、投影解的解析延拓和相位预算的组合定理。将实际张量、侧根和上游匹配关系代入同一个 Lean 声明仍待联编。[固定计划输入 #1766 @ cddd271b](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/cddd271b2a576a7247d5e2d5a9be606798fdfd58) · [后续只读输入 #1766 @ fe84a3b7](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/fe84a3b70425fbcff5e52293945d2446823a1e54) · [数值检查](../experiments/seed0-envelope/check.py) · [核心 Lean 定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedZeroEnvelope.lean)

## 将中心相位误差压到 $1/30000$

设 $H_0$ 是两个指定侧根的迫定完成，$P$ 是发布的水平相位中心，$L$ 是去相位运算 $L(P)_{ij}=P_{ij}-P_{i0}-P_{0j}+P_{00}$，$h$ 是正交水平投影。先用 #1766 的 `ForcedCompletion.Seed0.all_entries` 取得 $H_0$ 的 36 个复矩形，实部和虚部半宽均为 $2^{-18}$。对 $a=L(P)_{ij}$，以 40 阶 Taylor 多项式加减 $|a|^{41}/41!$ 包住 $\cos a,\sin a$，端点向外取整到 $2^{-48}$。分别取实部、虚部的最远端点，平方相加。36 项合计严格小于 $1.048\cdot10^{-9}$，单项小于 $2.911\cdot10^{-11}$。

写 $u=(H_0)_{ij}e^{-ia}$，则 $|u-1|\le1/1000$。因 $\mathrm{Re}\,u\ge999/1000$，有 $|\arg u|=|\arctan(\mathrm{Im}\,u/\mathrm{Re}\,u)|\le (1000/999)|u-1|$。故原去相位分支的真实提升 $q_{ij}=a+\arg u$ 满足 $\|q-L(P)\|_F\le1/30500$。利用 $hL=h$ 和 $h$ 非扩张，再对存储相位直接验得 $\|h(P)-P\|_F\le2^{-38}$，所以 $P_0=h(q)$ 满足 $\|P_0-P\|_F<1/30000$。旧 Lean 界 $11/5000$ 代入下述其他界会使相位包络超过 $0.011$，大于原预算。上述中心证书直接使用旧矩形的连续全称界，没有缩小严格侧根的输入范围。

## 二次预测器与严格收缩

用 $F(v)$ 表示 $H_0\odot e^{iv}$ 的 15 个复行内积，按先实后虚包装为 30 实数。先在 $H_0$ 的去相位规范求导并固定 $W=(A^TA)^{-1}A^T$，其中 $A=DF(0)X$。这样 `SeedAtlasPhysicalInverse.physical_inverse_norm` 和 `SeedAtlasProjectedVariation.projected_second`、`projected_third` 对应同一个 $H_0$ 与 $W$，且 $WA=I$。水平相位 $P_0$ 在最后用于相位预算。若直接以 $e^{iP_0}$ 代替导数里的 $H_0$，就需要先在导数输出端同步搬移行相位，才能继续用原 $W$。

取 #1766 保存的有理列 $U_0=VM_{th}+XZ_0$ 和 $B_0=XZ_2$。对同一参数 $w$ 使用

$$p(w)=U_0 w+\tfrac12 B_0[w,w],\quad G(w,z)=WF(p(w)+Xz).$$

$Z_2$ 的列按 16 个有序对展开，$\|w\otimes w\|_2=\|w\|_2^2$。原冻结基满足 $LX=0$（限于四个种子坐标），$LVM_{th}=M_{th}$，故两项正规校正均保持原种子。我们保留有理预测器的一、二阶残差，省去将它提升为精确切向与 Hessian 的误差传播。区间重放给出 $\|DF(0)U_0\|_F\le69/500000$，$\|DF(0)B_0+D^2F(0)[U_0,U_0]\|_F\le201/10^6$。算子界取 $u=1.000001$、$\beta=1.313$、$x=1+10^{-10}$，原存储切向满足 $\|U_0-U\|_F\le2^{-28}$。

混合项 $WD^2F(0)[U_0,X]$ 的 Frobenius 界小于 $2.885$。预测曲线的三阶系数 $W(D^3F(0)[U_0,U_0,U_0]+\sum_{\mathrm{sym}}D^2F(0)[B_0,U_0])$ 的界小于 $4.210$。这两项使用同一份有理左逆候选表和连续 Jacobian 矩形。令 $D$ 为矩形中点 Jacobian、$V_D$ 为其正规左逆，$E=A-D$。由

$$W-V_D=-WEV_D+(A^TA)^{-1}E^T(I-DV_D)$$

及 $I-DV_D$ 为正交投影，得到候选左逆表与 $W$ 的 Frobenius 误差至多 $31/20000$，见固定来源中的有理残差和两套张量检查。纯有限不等式由本轮脚本逐项重跑。

令 $R=100001/10^6$，$\tau=0.0023$，$d=\beta R^2/2+x\tau$，$s=uR+d$。对 $a=p(w)+Xz$、$\|z\|\le\tau$，沿 $ta$ 展开 $D_zG$ 到一阶。中心项为 $I$，切向线性项界为 $2.9R$，其余二阶线性项界为 $6xd$，三阶余项界为 $4xs^2$。因此同一正规闭球内

$$\|D_zG-I\|\le2.9R+6xd+4xs^2<0.390602.$$

该推导只用原全局投影导数常数 6、8 和一个混合二阶张量。对 $t\mapsto WF(p(tw))$ 作三阶 Taylor 展开，保留两项低阶残差。沿单位径向参数，预测曲线的一阶速度至多 $u+\beta r$，二阶速度至多 $\beta$。未投影四阶导数界为 $\sqrt{48}<7$，来自六列的 Cauchy–Schwarz、同一行对能量至多 $2\|v\|^2$ 和各行对能量和至多 $6\|v\|^2$。记 $s_1=u+\beta r$。由链式法则，曲线四阶导数界为

$$\frac85\left(7s_1^4+6\cdot5s_1^2\beta+3\cdot\frac72\beta^2\right)<130.$$

所以 $\|G(w,0)\|\le(8/5)((69/500000)R+(201/10^6)R^2/2)+4.3R^3/6+130R^4/24<0.001283$。严格自映射余量大于 $0.00011955$。由 Banach 定理得唯一 $\|z(w)\|<\tau$ 的投影零点，并且

$$\|P_0+p(w)+Xz(w)-P-Uw\|_F\le d+1/30000+R/2^{28}<0.008899.$$

## 从投影零点到同一物理相位

严格自映射使正规零点处于开校正球里。$D_zG$ 与 $I$ 的距离小于 1，故隐函数定理给出局部解析解。唯一性使其在原开参数球内逐点吻合，在闭球边界也与同一局部解析解限制一致。`corrected_full_residual` 将中心的全残差零芽扩张到整个闭球。

中心的解析匹配芽来自 #1766 的 `SeedAtlasSpecifiedSides.first_specified_sides` 和固定原版工程的 `positiveMatched_of_specified_side_triples`。把该芽的 36 个相位连续提升到上述中心分支，减去中心相位并作水平投影。由 $hL=h$、$L$ 在水平空间的单射性，以及冻结 $X$ 在 21 个自由去相位坐标上的可逆性，它可唯一写成 $p(w)+Xz_{\rm loc}(w)$。因 $z_{\rm loc}(0)=0$，在邻域内落在校正球中。该芽的完整 Gram 残差为零，从而也解同一个 $G$。这把原版匹配芽接到同一个正规根。完整 Gram 恒等式延拓后，$H_0\odot e^{i(p(w)+Xz(w))}$ 的去相位形式是 Hadamard，种子仍为 $\theta_0+M_{th}w$。

侧签名也可用同一个零芽延拓。对两侧分别采用上游 `MatchedO 1` 的签名等式，把右端的 $\chi(\theta)\mp i\sqrt{R(\theta)}$ 移到左端。系数是复矩阵条目的实解析表达式。#1766 的 `full_source_ellipsoid` 给出整个闭球上的 $R>19$，保证平方根实解析于开球、连续至边界，因此两个匹配等式延拓到同一闭球。水平相位 $Q=P_0+p(w)+Xz(w)$ 与该去相位匹配矩阵仅差行列相位，可以在 `SeedBallCert.hC1` 取零绕数。此段为数学接合；旧 4.33 的原版匹配消费者和 4.35 的 OQ 源数据仍需在同一个 Lean 工程中完成该实例。

结论只涉及编号 0 的 `hC1`。同一球的 Stage C 需要用该球的 $P,U,r,n$ 构造无偏向量覆盖并消费连续删边。Tao 的 155 标签定理消费另一份球覆盖，单独服务全域空 `records` 组装。空记录最大元仍需要所有 seed 与 edge 的真实字段、覆盖转移和 Fourier 锚点。

## 重放

从本仓根准备只读源快照及上游 `wholeball_basis.json`。该 JSON 的 SHA-256 为 `a201d41d0579d79b6f67077b8b2222878a3f54cc781395feb29b7449e7c29cd3`。[固定上游文件](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/proof/seed_atlas/cert/wholeball_basis.json)

```sh
git archive fe84a3b70425fbcff5e52293945d2446823a1e54 pursuits/mub6 | tar -xf - -C "$snapshot"
uv run --no-project python -B pursuits/mub6/experiments/seed0-envelope/check.py "$snapshot" "$basis"
```

重放只使用标准库，核对 atlas、冻结基与三个源数据包的哈希，并重新计算 Jacobian、切向、二次预测及混合/三阶张量的有理不等式。[固定有理证书](../experiments/seed0-envelope/certificate.json)

交付时还只读核对了 #1766 的后续提交。该版本已另行核验 $1/7500$ 的中心相位界、规范逆扰动、任意阶带权张量及预测曲线的一至五阶导数，可用于后续合并验证。这里的 $1/30000$ 中心证书、保留低阶残差的二次预测、四阶余项和解析根接合使用上文固定输入。[后续来源 @ 99b68ffa](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/99b68ffacc66ad0b744c330335f8b9c573a1240a/pursuits/mub6/routes/seed-zero-full-radius-strictness.md)
