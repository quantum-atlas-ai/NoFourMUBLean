# Signed seed：由完整平坦残差到八个有限中心

本页延续 [G32](signed-seed-cells.md) 的同一真实 signed seed，不把它推广为全部 seed。
公开源码为 `SignedSeedFlatEnergy`、`SignedSeedFiniteCenters`、`SignedSeedFiniteSourceCover`，
位于 `QuantumAlgorithm/OpenQuestions/MUB6/`；严格消费者为 `Tests.MUB6SignedSeedFiniteRegression`。
命名空间为 `QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed`。

## 1. 不是继续加密四角度网格

令 D(U) 为已有固定框架中的实际 comparison。它的四个 2×2 块分别含
两份 `e/2+√6·u/2` 和两份 `e/2−√6·u/2`，e 为 ±1，同块使用同一个 u。
定义实际残差 `E(D)=Σ(i,j<4)(|Dij|²−1)²`。精确恒等式为

`E(D(U)) = Σ(i,j<2)[9(|Uij|²−1/2)²+6(Re Uij)²]`。

没有丢掉正负配对，也没有把逐元素可行性拼成共同可行性。恒等式对任意复 U 成立。
任意真实 flat A 若 `‖A−D(U)‖F≤z`，则
`E(D(U))≤(2+z)²z²`，来自整个 Frobenius 预算，不额外乘以16。

## 2. 定量舍入与奇异中心的排除

按每个虚部的符号取 Sij=±i/√2。标量与求和界给
`‖U−S‖F²≤E(D(U))`，前提仅是每个 Uij 的模不超过1；酉性推出此前提。
故 `‖U−S‖F≤(2+z)z`。若后者严格小于1，S不可能奇异：
`‖I−U†S‖op<1`，Neumann 判据给可逆性。全部16个符号模式中，
非奇异者恰为8个酉模式；`goodSigns` 的完整有限计数已内核检查。

因此 exact flat comparison 与这8个符号矩阵给出真正双向对应；有限性是方程推论，
不是输入端限制相位。零残差部分属于高度对称构型的已知分类背景，未主张新颖性。
近似情形是这些中心的连续邻域，不是把真实相位强行离散。

## 3. 接回整个真实扰动 source

`actual_source_covered_by_eight_centers` 直接消费 G32 的实际 H、两向 Gram、
全部单位模、九相位匹配及闭能量球 `Σs²≤(1/32)²`。四有限角度索引和逆框架
不是输入；先由同源生成链取得 U，继而在同一个 U 上取得 S。

预算 z=1/8 给 `‖U−S‖F≤17/64<1`，K的两侧等距性给
`‖D(U)−D(S)‖F=√6‖U−S‖F`，所以真实 D 块被8个固定中心的闭球覆盖：

`‖Dactual−D(S)‖F≤(8+17√6)/64`。

这个约0.776的下块半径保守，不声称满足原Stage C的Record阈值或比原OpenAI更快。
它将G32剩余连续角度信息缩为固定有限中心附近的保守覆盖，仍需更细误差控制/B细化
以及两新增基的同源联合兼容性排除。真正非零源位移复用原G32的theta=1/64实例。

## 4. 正例、排除例与局限

实平衡酉矩阵 `r·[[1,1],[-1,1]]` 的所有entry模方为1/2，通过旧两项mixing
必要下界，却有 `E=12`，与真实flat距离≤1/8的预算矛盾。此为更强局部推理的
明确见证，不是4-MUB反例，也不是对上游全部Stage A判据的比较。

目前没有认证8个中心周围都不能延伸到四基；也没有全部seed覆盖、完整20×13
Jacobian、B/C最终执行或全域接受证书。不要把“所有真解进入8个邻域”说成
“8个邻域已全部排除”。先检验中心附近共同可行性的严格排除与可用半径，再谈全域。
数学新颖性及资源优势须与一手文献及同输入基线单独核验；仅Lean通过不作为创新。
