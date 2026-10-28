# R02：共同酉归约、原始基桥和精确三基

本页保留原结构推导及候选类型，不是当前进度快照。原始完整基语义见 [BasisModel](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisModel.lean)，共同坐标/原内积桥见 [BasisMatrixBridge](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisMatrixBridge.lean)，正式合同为 [631:G36](../contracts/pr631.md)。下文G01/G02等只是路线内部编号，与603/631冻结G都不同；候选名称不自动成为已证FQN。当前已落地接口及残余统一见 [proof-plan](../proof-plan.md)，此路线只处理结构前置与下界，不提供四基全域证书。

603已有精确三基、无损归约及Stage C two-six接口；它们现在与631完整基/Stage A成果处于同一研究组合，不再作为外部分支的预期依赖。该组合仍未合main，不继承旧PR的验证记录。[BasisColumnsBridge](../../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisColumnsBridge.lean)直接复用既有三基，不重做下面的张量表；[OpenAI Stage A](openai-stage-a.md)整理实际polar、全U(2)单元、框架与同见证comparison链。近似中心认证、真实Jacobian、seed/B全覆盖、同源C以及全域执行仍为残余。下面推导可供数学复用，但不按旧候选清单重复派发已落地目标。

## 原始量词和可执行表示

建议原始消费者保留实际正交归一基：

```lean
abbrev Basis6 :=
  OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))

def BasisUnbiased (a b : Basis6) : Prop :=
  ∀ i j, Complex.normSq (inner ℂ (a i) (b j)) = (1 / 6 : ℝ)

def BasisMUBFamily {k : ℕ} (b : Fin k → Basis6) : Prop :=
  ∀ r s, r ≠ s → BasisUnbiased (b r) (b s)
```

矩阵列与基向量对应，不能误用矩阵行。裸矩阵的建议表示是 `A : Fin k → Matrix (Fin 6) (Fin 6) ℂ`，要求每个 `A r` 属于 `Matrix.unitaryGroup (Fin 6) ℂ`，以及

```lean
∀ r s, r ≠ s → ∀ i j,
  Complex.normSq (((A r)ᴴ * A s) i j) = (1 / 6 : ℝ)
```

使用 `Complex.normSq` 可以只处理实代数等式，最后用实际存在的 `Complex.normSq_eq_norm_sq (z : ℂ)` 换回模方陈述。两种表述的左内积均共轭线性，右内积均线性。

## G01：无需额外假设的共同酉标准化

对任意原始基族 `b`，固定 `b₀ := b 0`，将所有基通过同一个线性等距等价 `L := b₀.repr` 映射。

- `c r := (b r).map L` 仍是正交归一基。
- `c 0 i = EuclideanSpace.single i 1`，由 `OrthonormalBasis.map_apply` 和 `OrthonormalBasis.repr_self`。
- `inner ℂ (c r i) (c s j) = inner ℂ (b r i) (b s j)`，由 `LinearIsometryEquiv.inner_map_map`。

这一归约不依赖任何特定 Hadamard 族，不要求所有非标准基属于 Fourier 族，也不要求相位来自有限集。若同时要执行矩阵标准化，取 `U := (A 0)ᴴ`、`C r := U * A r`。`C 0 = 1`，且

\[
(UA_r)^*(UA_s)=A_r^*(U^*U)A_s=A_r^*A_s.
\]

这里应从 `A 0` 的酉性取两个方向的逆恒等式，不能只用未经核验的左逆。锁定源码的 `Matrix.mem_unitaryGroup_iff'` 把酉性化为 `star A * A = 1`，`Matrix.mem_unitaryGroup_iff` 化为 `A * star A = 1`；平方矩阵已经证明左右条件等价。`Matrix.star_eq_conjTranspose` 和 `Matrix.conjTranspose_mul` 给出实际共轭转置规则。

可以只冻结以下基础 G，避免重复处理任意共同变换的存在：

```lean
theorem basisUnbiased_map_iff (a b : Basis6)
    (L : EuclideanSpace ℂ (Fin 6) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 6)) :
    BasisUnbiased (a.map L) (b.map L) ↔ BasisUnbiased a b

theorem basis_repr_map_self (a : Basis6) :
    a.map a.repr = EuclideanSpace.basisFun (Fin 6) ℂ
```

第二条完整基相等可用 `OrthonormalBasis` 的函数外延，逐列改写 `map_apply`、`repr_self`、`EuclideanSpace.basisFun_apply`。不要为构造它引入 `unitaryBasis` 之类尚不存在的 FQN。

## G02：直接由正交归一基产生完整矩阵族

最短的全题桥是直接用第零基作坐标基，不必先实现裸矩阵到连续算子接口：

```lean
noncomputable def transition (a b : Basis6) : Matrix (Fin 6) (Fin 6) ℂ :=
  a.toBasis.toMatrix b
```

锁定源码给出以下实际 FQN 和完整特化关系：

- `Module.Basis.toMatrix_apply`：`a.toBasis.toMatrix b i j = a.toBasis.repr (b j) i`。
- `OrthonormalBasis.coe_toBasis_repr_apply`：右端等于 `a.repr (b j) i`。
- `OrthonormalBasis.repr_apply_apply`：等于 `inner ℂ (a i) (b j)`。
- `OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary (a b)`：`a.toBasis.toMatrix b ∈ Matrix.unitaryGroup (Fin 6) ℂ`。
- `Module.Basis.toMatrix_self`：`a.toBasis.toMatrix a.toBasis = 1`；配合 `OrthonormalBasis.coe_toBasis` 得到 `transition a a = 1`。
- `OrthonormalBasis.sum_inner_mul_inner (a) (x y)`：`∑ i, inner ℂ x (a i) * inner ℂ (a i) y = inner ℂ x y`。

由最后一条和 `inner_conj_symm`，逐项展开得到

\[
(\operatorname{transition}(a,b)^*\operatorname{transition}(a,c))_{ij}
=\langle b_i,c_j\rangle.
\]

于是对任意四基，把 `A r := transition (b 0) (b r)`。这一步直接给出 `A 0 = 1`、全部酉性及全部两两 unbiased 条件，覆盖的是所有原始基族。

建议冻结的 G02 最终类型：

```lean
theorem transition_gram (a b c : Basis6) (i j : Fin 6) :
    ((transition a b)ᴴ * transition a c) i j = inner ℂ (b i) (c j)

theorem basis_four_to_standard_matrices
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    ∃ A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ,
      A 0 = 1 ∧
      (∀ r, A r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
      (∀ r s, r ≠ s → ∀ i j,
        Complex.normSq (((A r)ᴴ * A s) i j) = (1 / 6 : ℝ))
```

这类存在性桥只需要正向存在；只有下界的矩阵构造需要反向基桥。反向可把列 `v i := WithLp.toLp 2 (fun j => U j i)` 放入 `EuclideanSpace ℂ (Fin 6)`，由 `Uᴴ * U = 1` 和 `orthonormal_iff_ite` 得 `Orthonormal ℂ v`。实际全局构造 `basisOfOrthonormalOfCardEqFinrank hv card_eq` 生成 `Module.Basis`，再用 `Module.Basis.toOrthonormalBasis`。维数等式可由 `finrank_euclideanSpace_fin` 得到。两条实际 simp 引理 `coe_basisOfOrthonormalOfCardEqFinrank`、`Module.Basis.coe_toOrthonormalBasis` 保证构造后的基向量仍恰好是原矩阵列。这不会把线性独立误当成完备性。

## G03：2 × 3 张量积的三基精确构造

这一部分不用数值近似、不用概率搜索、不用复指数。令

\[
s_2=\sqrt2,\quad s_3=\sqrt3,\quad
\omega=(-1+i s_3)/2.
\]

正平方根的正性、非零和 `s₂² = 2`、`s₃² = 3` 由 `Real.sq_sqrt` 等实数引理给出。精确复数恒等式为

\[
\omega^2+\omega+1=0,\quad \bar\omega=\omega^2,
\quad |\omega|^2=1.
\]

定义二维的三基矩阵

\[
P_0=I_2,\quad
P_1={1\over s_2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\quad
P_2={1\over s_2}\begin{pmatrix}1&1\\i&-i\end{pmatrix}.
\]

即 `P₂ = diag(1,i) P₁`。`P₁` 可复用本库 `QuantumAlgorithm.Hadamard : Matrix Bool Bool ℂ`，`QuantumAlgorithm.hadamard_unitary`。若统一选 `Fin 2` 则用索引等价重标，而不是擅自把 `Bool` 改成 `Fin 2`。也可只在 2 × 3 构造中暂用 `Bool × Fin 3`，最后统一重标到 `Fin 6`。

两个非标准基的相对 Gram 矩阵为

\[
P_1^*P_2={1\over2}
\begin{pmatrix}1+i&1-i\\1-i&1+i\end{pmatrix}.
\]

四项模方都等于 `1/2`，因为 `normSq(1±i)=2`。与 `P₀` 的 unbiased 性就是矩阵每项模方 `1/2`。所有三矩阵都是酉矩阵。

定义三维的三基矩阵

\[
Q_0=I_3,\quad
Q_1={1\over s_3}
\begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix},\quad
Q_2=\operatorname{diag}(1,\omega,\omega)Q_1.
\]

`Q₁` 的行/列正交性直接由 `1+ω+ω²=0`；对角缩放酉，因为每个缩放因子模方 1。注意 `Q₂` 使用相位 `ω^{x²}`；在 `Fin 3` 的有限表中就是 `(1,ω,ω)`，无需先形式化模算术或有限域。

`Q₁ᴴ Q₂` 的对角项为 `(1+2ω)/3`，全部非对角项为 `(2+ω²)/3 = (1−ω)/3`。这是因为对所有 `t ∈ {0,1,2}`，精确 Gauss 和

\[
\sum_{x=0}^2\omega^{x^2+tx}
=\begin{cases}1+2\omega&t=0,\\2+\omega^2&t=1,2.\end{cases}
\]

两个取值都有模方 3：`1+2ω = i√3`，`1−ω = (3−i√3)/2`。除以 3 后模方为 `1/3`。这给出所有 3 × 3 Gram 项的精确证据，包含退化的 `t=0` 分支。

最终三组六维基取

\[
T_r=P_r\otimes Q_r\quad(r=0,1,2).
\]

全部酉性可复用 `QuantumAlgorithm.tensorGate_unitary` 或锁定 Mathlib 的 `Matrix.kronecker_mem_unitary`。相对 Gram 的因子分解

\[
T_r^*T_s=(P_r^*P_s)\otimes(Q_r^*Q_s)
\]

由 `Matrix.conjTranspose_kronecker`、`Matrix.mul_kronecker_mul`，故每项模方等于 `(1/2)(1/3)=1/6`，用实际 `Complex.normSq_mul (z w : ℂ)`。对反向基对 `s,r` 应利用 Gram 共轭转置和 `Complex.normSq_conj`，或直接有限穷举全部 6 个有序不同标签对，不遗漏方向。

`Fin 2 × Fin 3 ≃ Fin 6` 的实际等价为 `finProdFinEquiv`（目标 `Fin (2 * 3)` 定义化为 `Fin 6`）。索引重标必须同时作用于行和列，以保持矩阵酉性；最终原始基索引也要重标。`Bool × Fin 3` 路径还需实际 `Bool ≃ Fin 2` 的等价，不能假设 FQN。

建议三个可分离冻结 G：

1. `qubitThreeMatrices`：三矩阵全酉、所有不同标签的 Gram 项模方 `1/2`。
2. `qutritThreeMatrices`：上式三矩阵全酉、所有不同标签的 Gram 项模方 `1/3`。
3. `exists_three_mub_bases : ∃ b : Fin 3 → Basis6, BasisMUBFamily b`：张量积、重标、矩阵到正交归一基桥，必须验到原始基消费者。

前两条的精确矩阵可以用 `!![...]` 向量矩阵表示和 `fin_cases` 展开，复数等式用 `Complex.ext` 分别处理实虚部，`ring`/`field_simp`/`nlinarith [Real.sq_sqrt ...]` 收尾。`normSq` 的实际入口为 `Complex.normSq_apply`、`Complex.normSq_ofReal`、`Complex.normSq_inv`、`Complex.normSq_mul`。不要把 `native_decide` 在不可计算实数上当作自动证书；所有平方根关系要走实数定理。

## 边界和全题剩余义务

- 一般维数版本必须要求 `0 < n`；`n = 0` 时矩阵项和基向量条件全为空，任意基族数量可出现。本题固定 6 后没有该退化。
- 基标签不同要求对应基全部 unbiased，不应另加“Hadamard 族分类完备”或有限相位假设。
- 三基张量构造只能证明下界 3；它不能推出所有六维 unbiased 基必须为乘积基。
- 标准化只移除共同酉自由度，未分类任意复 Hadamard。后续证书仍须完整覆盖标准化后全部连续相位变量和所有奇异/边界分支。
- 完整 `N(6)=3` 可表达为 `exists_three_mub_bases` 与 `¬ ∃ b : Fin 4 → Basis6, BasisMUBFamily b`。若需要 `∀ k, ... → k ≤ 3` 的最大值消费者，另用 `Fin.castLE` 把任意 `k ≥ 4` 家族限制成四基；这一步不需要新的分析假设。
- 本页的候选名字不是编译结果。已落地的共同坐标/反向完整基/三基复用分别以正式模块、完整冻结类型和本轮PR证据为准；未实现的提议仍不算已证，任意四基上界仍未完成。

## 实际核查源码位置

- Mathlib `Analysis/InnerProductSpace/PiL2.lean`：`OrthonormalBasis`、`repr`、`map`、基/矩阵酉性、`Matrix.toEuclideanLin`。
- Mathlib `Analysis/InnerProductSpace/Orthonormal.lean`：`basisOfOrthonormalOfCardEqFinrank` 和系数不变引理。
- Mathlib `LinearAlgebra/Matrix/Basis.lean`：`Module.Basis.toMatrix`、`toMatrix_apply`、`toMatrix_self`。
- Mathlib `LinearAlgebra/UnitaryGroup.lean`：`Matrix.mem_unitaryGroup_iff`、`Matrix.mem_unitaryGroup_iff'`、`Matrix.kronecker_mem_unitary`。
- Mathlib `LinearAlgebra/Matrix/Kronecker.lean`：乘积和共轭转置公式。
- Mathlib `Data/Complex/Basic.lean` 与 `Analysis/Complex/Norm.lean`：精确模方和范数平方桥。
- 本库 `Foundations/Core/Qubit.lean`：`QuantumAlgorithm.Hadamard`、`hadamard_unitary`、`Inner`、`inner_applyGate`。
- 本库 `Foundations/Core/Tensor.lean`：`TensorGate`、`tensorGate_mul`、`tensorGate_conjTranspose`、`tensorGate_unitary`。

## 原全局 A：极分解到全 U(2) 的必要桥

已读取固定 `openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` 的 `completion.tex` 原文，重点为 `completion:polar`、`completion:unitary-cover`、`completion:recursion`。原文不是先假设中心是 Hadamard：`E₀,B₀,C₀` 是存储中心的固定块，`K_B,K_C` 是其固定补空间的正交归一框架；每个实际解 `H′` 在整个 seed ball 上共用它们。

关键链条是：

1. 由实际 `H′ᴴH′ = 6I`，压缩到 `Y := K_Cᴴ D′ K_B`，证明
   `6I − YᴴY = K_Bᴴ B′ᴴB′ K_B + K_BᴴD′ᴴP_C D′K_B` 正半定。
2. 由 seed 的联合半径、框架下奇异值下界及块正交方程给出 `trace(6I−YᴴY) ≤ q < 6`。联合范数必须按共享 seed 坐标算一次；把共享 `a` 计入两次会改变合同。
3. 对 deficit 的两个特征值 `ℓ₀,ℓ₁`，正半定与 trace 界给 `0 ≤ ℓ_j ≤ q < 6`，于是 `YᴴY` 特征值 `6−ℓ_j` 严格正。这里的严格不等式是 inverse-square-root 合法性的核心，不能让 `q=6` 通过。
4. 构造酉矩阵 `V` 并证明 `‖Y − √6 V‖_F ≤ q/(√6+√(6−q))`。
5. 对这个任意 `V ∈ U(2)` 使用闭参数域及闭网格覆盖，再经有限树全部叶子的排除/覆盖分流。不能只覆盖数值采到的 `V`，也不能由框架/提案失败推出某个 seed 无解。

Lean 方面，针对固定 2 × 2，无需依赖尚未找到的现成 polar decomposition FQN。可直接用实际 `Matrix.IsHermitian.eigenvectorUnitary`、`Matrix.IsHermitian.spectral_theorem`、`Matrix.IsHermitian.trace_eq_sum_eigenvalues`（`Analysis/Matrix/Spectrum.lean`），以及 `Matrix.PosSemidef.eigenvalues_nonneg`（`Analysis/Matrix/PosDef.lean`）构造谱分解。

设 `W` 是 deficit 的酉特征向量矩阵，`Λ_j=6−ℓ_j>0`。令

\[
V=Y W\operatorname{diag}(\Lambda_j^{-1/2})W^*.
\]

直接计算 `VᴴV=I`，平方矩阵得到完整酉性。`Y = V W diag(√Λ_j) Wᴴ` 随后由矩阵乘法和 `sqrt²` 关系得到，最终误差仅为两个实数的平方和。这避免将原文的“经典最近酉性质”作为额外公理。

建议冻结为两个独立对象：`PolarDefectData` 保存 `Y`、deficit PSD、trace 界和 `0≤q<6`；`polar_unitary_enclosure` 返回一个实际 `V ∈ Matrix.unitaryGroup (Fin 2) ℂ` 和精确 Frobenius 距离上界。PSD、trace 的前置需从实际 `H′` 和固定框架证明，不能把 `V` 的存在预放进 `PolarDefectData`。

误差证明的实数子引理为

\[
\sqrt6-\sqrt{6-\ell_j}
 =\frac{\ell_j}{\sqrt6+\sqrt{6-\ell_j}}
 \le\frac{\ell_j}{\sqrt6+\sqrt{6-q}},
\quad
\ell_0^2+\ell_1^2\le(\ell_0+\ell_1)^2\le q^2.
\]

需分别证明分母正性和平方根单调性；不要先清分母而遗漏符号。Frobenius 范数可以直接定义为 `Real.sqrt (∑ i, ∑ j, Complex.normSq (Y i j))`，或明确 `open scoped Matrix.Norms.Frobenius`。锁定 Mathlib 的 `Matrix.frobenius_norm_def` 存在，但默认矩阵 norm 与 Frobenius、Euclidean operator norm 的实例不能混用；本证明同时需要两种范数，建议给 Frobenius 显式定义，operator norm 经 `Matrix.toEuclideanLin` 表示。

U(2) 参数化保留四个闭区间 `α∈[0,1/2]`、`t∈[0,1/4]`、`β,γ∈[0,1]`。`t=0`、`t=1/4` 会导致某些项为零，零项相位任取，不能在参数化证明中除以 `z` 或 `w`。det 的平方根相位取半区间以消掉 ± 重复即可；覆盖允许重复，不能把唯一性当必要条件。网格、二分子盒都使用闭集，边界相邻多重归属不妨碍覆盖。

本轮已冻结的 flatness 展开、负权重二次界、flat direction 总界直接进入 `completion:directional-exclusion`，与此前普通结构 helper 区别在于它们是原全局 Stage A 实际排除单元的必要证明义务。方向 `y` 可任意选，合法性来自最终严格违反必要不等式，不需要求解器收敛、最近方向或浮点 function 单调。特别是二次误差必须用 `max(0, max(-y_D))`，不能换成 `max y_D`。仍需种子两复方程余项、线性 support bound、真实 D/J/半径与认证舍入把本轮 algebra 接到实际单元。

## 原全局 B：保覆盖归纳的可冻结接口

已读取同一固定 commit 的 `refinement.tex` 全文，重点为 `refine:iteration-certificate`、`refine:rho-certificate`、`refine:cover-preservation`、`refine:batch-cover`。建议以原文实际的“等价类解集合”作为数学语义，而不是把 tangent 参数当成 Hadamard 流形的光滑坐标。

`SolutionSet P R` 包含所有存在水平位移 `δ`、`‖δ‖≤R`、真实 `F(P+δ)=0` 的允许等价类。允许等价操作保 extendibility 的桥应先冻结；失败父球必须保留同一集合。原文真正需要的是集合包含，不是每个 tangent point 对应唯一解。

第一层，关系迭代只需有限 upper-bound invariant：若真正距离 `d≤b`，每一项被证为 `d≤ψ_P(b)`、`d≤ψ_Q(b)`，则 `d≤min(b,ψ_P(b),ψ_Q(b))`。所有系数非负保证 `n_Q(d)≤n_Q(b)`；原始 bound 可向外替代，有限停止也保不变量。不能要求不必要的 contraction，不能假设 rounded evaluator 在不同实数输入上单调。

第二层，`ρ` 二分证书仅保存“最后一次成功 trial `ℓ`”和 `0<ρ≤ℓ`、真实 `Dhat(ℓ)<a`。由 evaluator 的统一语义 `tangentDistance≤ℓ → distance≤Dhat(ℓ)` 得到整个 `ρ` 球覆盖。这个接口允许 heuristic 二分但不相信 heuristic。`k_Q=0` 的算子 sigma=0，`k=0` 的 tangent box 是 ℝ⁰ 单点，均须显式覆盖。

第三层，对固定 parent 的盒树冻结四种成功叶语义：

- outside：盒中没有该 parent 的真实解；
- direct/child assignment：盒中该 parent 的所有解属于当前某个 child sphere；
- blocker assignment：盒中所有解属于严格较早、已经整体成功的 parent sphere；
- split：全部 `2^k` 闭子盒覆盖该盒，且每个孩子成功。

形式化可定义有限归纳树和 `CoveredSolutionsOfBox`，树归纳只推出每个成功盒的解集合包含；不能从一个 subbox 成功去 `mark` 整个 base box。whole-box mark 必須另带 `∀η∈baseBox, ‖η−η_q‖≤ρ` 的独立角点证书。

第四层，对按顺序处理的 parents 做外层有限归纳：每个更早成功 parent 的解集合已被当前 atlas 覆盖。当前 parent 若全部 base boxes 成功，才加入 blocker；失败不加入 blocker，进入 bad 列表。处理期间产生的 children 自身是有认证的真实集合，可以立即复用，不要求其 unfinished parent 已覆盖。atlas 中心、tangent、Root 常数固定；只有半径增长，集合单调扩大，故以前的包含关系保持。

第五层，最终得到精确包含

\[
\bigcup_{\text{input }(P,R)}\mathrm{SolutionSet}(P,R)
\subseteq
\bigcup_{\text{final atlas }(Q,r)}\mathrm{SolutionSet}(Q,r)
\cup
\bigcup_{\text{bad }(P,R)}\mathrm{SolutionSet}(P,R).
\]

bad 空才是完成覆盖；中间 partial batch、zero exit 之外的单独 count marker 或 atlas 中少量好球都不是它。对 batching，把每个 final child 的 `r≤τ` 及其不可变数据身份映射到实际 emitted record `Q,τ`；最后还要证明所有 final child insertion indices 都存在于完整 batches 中。发布时间早于 B 结束不影响局部半径扩大，但全局结论需要最后所有 batches 和 no-bad/成功退出证据。

可冻结的数学 G 为 `box_tree_sound`、`ordered_parent_cover_preservation`、`batch_radius_cover`，它们与程序审计分开。最终还需一个“真实完整执行实例满足这些合同”的证书，而不是新造一个仅在假设 complete/runSucceeded 下推导覆盖的包装定理并称全局完成。原 C++、原 records、fallback 全分片、一侧舍入和程序分支到上面五层的对应目前仍是全题残余。

## 完整基反向表示的主线复用

用Matrix.toEuclideanCLM将实际酉矩阵映为EuclideanSpace上的酉连续线性算子，Unitary.map_mem保酉，Unitary.linearIsometryEquiv取得完整复线性等距等价。映射EuclideanSpace.basisFun得到实际完整ONB，无需从裸QState列另证明cardinality/span。公共basisFromUnitary只负责该结构；card G38须证明第j向量恰为U第j列、坐标矩阵U、精确inner=(UᴴV)ij，并将已证三矩阵族返回实际Fin3→Basis6。

固定#603的CanonicalProductBases候选矩阵/证明来自2012 product-triple构造，原记录明确qa registry尚未绑定；候选namespace不能消除来源义务。官方arXiv1203.6887v2固定标题、作者与页2 Lemma1的T0可核；全文构造/column phase排序仍须逐项检查，元数据统一身份须由真实registry返回。当前无qatlas CLI/工具，不自行生成qa主键；候选只作读取/源审材料，不继承其三基证明的编译或范围结论。
