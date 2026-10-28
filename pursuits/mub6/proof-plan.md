# MUB6：当前数学状态、已证转换与残余题

## 1. 原始命题与成果类型

对任意 `B : Fin 4 → Fin 6 → QState (Fin 6)`，原模型 `QuantumAlgorithm.MUB.IsFamily B` 要求每组是完整正交归一基，且每对不同基的全部 36 个平方重叠都恰为 `1/6`。终点是 `¬ QuantumAlgorithm.MUB.FourBasesExist`，再结合精确三基存在性给出 `N(6)=3`。不限制第二基为 Fourier/Karlsson 族、候选为乘积态、相位为离散集合，也不容许浮点容差。

本研究是已发表完整证明主张的独立核验与形式化，不是已认证的首次数学解决。OpenAI 固定预印本声称在指定机器算术、编译器及完整计算条件下完成全局排除；公开 Lean 的 Fourier/五基端点范围更弱。两者不矛盾，较弱 Lean 也不推翻原论文。**本包尚未闭合任意四基上界，缺 Lean 或缺公开执行包也不认证该数学问题仍无人解决。**

题目与完整合同分别见 [题目卡](../../questions/mub6.md) 和 [card](card.md)。本页是唯一详细当前数学快照；路线文件保留各桥的推导，不作为另一份进度数据库。

## 2. 已解决部分及精确作用

### 无损题目转换（G1–G19）

`isFamily_applyCommonUnitary_iff`、公共相位接口和正振幅规范化保留完整 `IsFamily`。`fourBasesExist_iff_unbiasedTriple` 是任意四基与三酉矩阵 `U,V,W` 的等价：三个矩阵以及全部三个相对矩阵 `UᴴV,UᴴW,VᴴW` 的元素模方均为 `1/6`。所有反向基对与全部坐标均保留。

进一步以正数 `q=√(1/6)` 去归一化、去相位，得到三任意复矩阵 `H,K,L`：每个 `AᴴA=6I`，所有元素模方为 1，三个相对矩阵元素模方为 6，三首行及 H 首列为 1。相对重叠缩放因子是 `q⁴=1/36`，不是 `1/6`。

`QuantumAlgorithm.MUB.fourBasesExist_iff_linear132` 给出真正双向、无额外族限制的转换：

```lean
FourBasesExist ↔
  ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
  ∃ Y Z : Matrix (Fin 5) (Fin 5) ℂ,
    ReducedHadamardSystem132 P Y Z
```

Gram 正交导出精确行列和，19 个被省略复坐标由有限仿射和重建；完整 Gram、单位模与交叉重叠约束仍在重建矩阵上检验。`16+25+25=66` 个复槽、132 个实槽是**环境坐标数，不是解空间维数**。`reduced132_component_bounds` 将每个可行解放入闭根盒 `[-1,1]^132`。

代码在 [ComplexHadamardLinear](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/ComplexHadamardLinear.lean)，完整类型绑定在 [MUB6LinearRegression](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。因此原题确实转换成这个完整多项式可行性问题；**可行域为空尚未证明**。

### 局部叶规则与被排除的错误路线（G3、G6–G7、G11–G15、G19、G24）

精确有理矩形界、列 Hermitian 重叠及相对矩阵重叠规则均有闭边界可靠性。132 坐标的消去末列、H 的八个边界和第九角点单位圆约束可作局部叶规则；严格分离才排除，接触圆周不得排除。

`RationalBoxCover.check_sound` 通过树结构要求两个闭孩子全部接受，拒绝未决分支与非法切分。原命题消费者保留具体证书与 `check root c=true`，并没有制造一个全根接受证书。

`MUBCover.entry_only_root_never_accepts` 证明仅用逐元素模长的任何有限树都不能接受原根。那个幸存的松弛平坦矩阵已经另证非酉，**不是四基反例**。今后的全域证书必须利用真正耦合的 Gram/交叉约束，不能只增加这一条错误路线的切分深度。

### 精确下界与固定 T0 排除（G20–G23）

[2012 Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md) 保存明确 2×3 乘积构造以及：

- `QuantumAlgorithm.MUBProduct.bases_isFamily` / `threeBasesExist`：原模型中的三基存在；已知下界，不是新上界。
- `QuantumAlgorithm.Papers.McNultyWeigert2012.canonicalUnextendibilityRestricted`：对**任意复向量**，不可能同时无偏于这个固定 T0 的 18 个基向量。`QuantumAlgorithm.MUBCanonicalCertificate.no_solution` 是实际有限代数反证，物理内积到标量条件的桥已经给出，没有未知证书前提。
- `canonical_no_four_nearby`：固定实例的紧致性推论，存在一个开放排除邻域；定性半径本身不可计算。
- `Quantitative.canonical_no_four_within_explicit_radius`：前三基逐复系数距离≤`τ=1/423795496418784` 时，不满足四基原模型。有限反证的系数 `C=93429342244` 给未归一化半径 `δ=1/20180737924704`，误差≤`108δ`，且 `C·108δ=1/2`；实际第一基规范化及去归一化的总放大≤21，`21τ=δ`。

邻域允许非乘积扰动，第四向量任意；它仍是**固定锚点的局部结论**。原文 Theorem 1 的 T1、全部乘积三基分类/运输及其余论文终点不在该受限答卷中。T0 只可标为 `restricted`，不能标整篇/整题完成。

### 两个实际柱形局部排除区（G25）

[canonical-cylinder](routes/canonical-cylinder.md) 将已证半径接回 132 坐标，仿射重建误差放大为16/5。一个正宽非空闭柱只收窄 P/Y 的82实坐标，剩余50个Z坐标自由。`canonical_fiber_mem` 接精确 H/K；`feasible_swapOthers` 保留全部交叉条件，将证书运输到另一个只收窄P/Z的柱。两个区域不同，但其并集不覆盖原根。

### Sun 指定源与 48 域几何（G26–G27）

固定来源 arXiv:2610.12180v1 §9.3 / Appendix D，不是 OpenAI 全域计算。原生复跑与本仓 Lean 分开记账，实际运行证据仅在原 PR。

[graph-gram-obstruction](routes/graph-gram-obstruction.md) 的有限表包含1128个不同标签配对、36条可能边。键列表等式、整数矩形与二着色都有内核认证；旧表消费者仍显式要求 `EnclosesOverlaps` / 全候选表示。

[direct-domain-separation](routes/direct-domain-separation.md) 使用实际复指数的解析尾界与可靠有理复数求值，移除对旧 C++ 矩形语义的依赖。48行全部1176个 `a≤b` 代表（含48个同标签）有内核检查，因此同域内不同角度也能处理，不要求每域唯一根。small域给六列 Gram 缺陷>`1/1200`；原48个large闭域给>`1/7500`，甚至不能选出三个两两正交向量。每列有独立连续角度及单位整体相位。

`flat_vector_phase_representation` 保留完整闭 `[-π,π]^5`，由真实平坦归一化向量构造相位代表，非零分母来自原模型。**实际共同无偏候选全部落在这48个域的覆盖仍未闭合**；也没有所有源矩阵的覆盖。不能将原生 PASS、根数量或有限表可靠性代替这个全称义务。

### 保根覆盖与原 Stage C（G28–G30）

[root-preserving-cover](routes/root-preserving-cover.md) 从真实沿线段导数得到逐行 secant；对任意预条件矩阵 M，有零点恒等式 `x=m−MF(m)+(I−MA)(x−m)`，无可逆/q<1/唯一根前提。有理 F/J 包围检查器、保根交集和闭二分构成可靠 `CoverTree` 解释器，拒绝漏孩子、伪造误差、未决分支、域外切分与把点盒当空盒。

`MUB6Root.no_four_of_polynomial_cover` 完整消费者仍要求真实 H 的静态有理包围、固定第二基以及**整个 phaseRoot 的具体接受树**。后两者不是定义成真的条件；目前没有 Sun 源或任意源的全根接受实例。严格回归中已闭合的 all-ones 非线性小盒不是 Hadamard/MUB 证书。

[global-proof-first](routes/global-proof-first.md) 的 `MUB6Global.no_four_of_ball_graphs` 按原 OpenAI Stage C 保留一个共享 source/displacement，导出十二不同球标签、两不交 O 六团及全部36跨组 U 边。它仍要求全候选球覆盖、同源保边和无 `TwoSixPattern`；允许三角形/单六团，不错误地套 Sun no-third 判据。

[audit](audit/README.md) 只检查实际 Record 字节格式、批半径、失败有序子序列、fallback 与最终四分片来源链。合成防腐测试、11项路径预检及部分原文标量验算均不认证机器算术、原 runner 或全局执行。

## 3. 融合后的完整基模型与全局几何

冻结合同分别用 `603:Gn`、`631:Gn` 标识：[603](card.md)、[631](contracts/pr631.md)。G编号不跨来源合并；当前研究按下面的 unit 图恢复，不机械地按历史 G 顺序续做。源码组合与验证分开记账，本轮受测版本、实际命令与退出码以两个 PR 为准。

### 完整基模型和具体三基复用

631 的 [BasisModel](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisModel.lean) 使用实际 `OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))`。603 的六个正交归一 QState 列在六维数学上也是完整基，不能因为表示不同就说它的下界不完整。

组合新增 [BasisColumnsBridge](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/BasisColumnsBridge.lean)，通过已有 `columnMatrix_mem_unitary` 与 `basisFromUnitary` 正向实现完整基，反向使用标准完整基坐标和 `basis_coordinate_overlap`；两个方向均保精确复内积，不只保模方。`mub_family_exists_iff_complete_bases n` 保任意族大小的存在性，`four_bases_exist_iff_complete_bases` 对应原四基终点。`three_complete_bases_exist` 直接消费已证 `MUBProduct.threeBasesExist`，不重复 H/K 构造或 Gram 算术。完整类型和实际构造消费者见 [严格回归](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。这些是模型/下界桥，不提供四基上界。

### seed / Stage A 已有链与实际条件

详细推导在 [OpenAI Stage A](routes/openai-stage-a.md)。631 成果包括原任意四完整ONB→真实去相位H→共享九相位seed、两个真实消失和式；任意U(2)闭参数/有限四索引、真实两阶弧度导数与 sharp Taylor；共享seed余项/方向抵消与条件支持；真实分块双Gram、PSD/trace→polar、中心/实际算子界、显式逆与kernel框架、真实comparison三块平方和及条件z。

G56 给精确消失seed的十框架/逆证书，逆范数≤`1/√2`，但不自动认证近似存储中心。G53 在真实中心证书、共享能量和 `q<6` 下实际生成 polar 与四索引，给

`z ≤ √((Rs(√6+A*)/min(mB,mC))²+(6π/N+p)²)`，其中 `A*=min(2,‖E0‖+Rs)`、`q=Rs²(1+(A*²+6)/mC²)`、`p=q/(√6+√(6−q))`。

G57 给实际comparison rowblock的 `L=max(√6,‖C0‖√(1+(‖E0‖/mB)²))`、D max界与 `‖D PK‖=√6`。G58 原实现增加了GC/C核等前提，须作为加强前提的修订合同而非原v1完成；其旧公共输出不保z。组合的 [联合消费者](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionComparisonJointConsumer.lean)一次保同一polar、四索引、U、D及cell/z/L/D/DPK，避免拼接独立存在性。完整类型与真实π/3实例见 [联合回归](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。

G59 从精确消失seed证书以 `Rs=0,N=4` 返回生成cell，误差仍为`3π/2`，非零误差、更非accepted cover。[消失seed联合推导桥](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/CompletionVanishingSeedJoint.lean)进一步把联合消费者的全部中心证书从G56构造路径**推导**出来（GB/GC规范Gram逆公式字面进入公共输出），并在 `mB=mC=√2` 下给出 `Rs<1⇒q<6` 的统一半径margin；真实正半径实例取 `Rs≤1/2`（π/3在该margin下不可行，精确seed比通用mC=2更紧）。近似中心认证不在此范围。真实20×13 Jacobian、完整seed覆盖、B细化与同源C可靠图、可靠算术及实际全域证书仍未消去。

### 按当前 GOALS schema 组织的完整工作 unit

[GOALS](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/GOALS.yaml)的 unit 仅使用 `abstract` / `tier` / `depends_on` / `write_scope` / `gs`（含各 G 的 `acceptance`）。下面是数学状态与恢复入口，不向GOALS添加运行status、路线百分比或第二套metadata。父unit保持原终点；精确复用FQN在合同，不把2017 ODE或2019 SQ整算法终点冒作辅助引理前置。新MUB工作unit是完整数学工序，不是每个helper一个unit；历史进度只留PR。

| 工作unit | 已有接口/数学作用 | 当前残余与验收终点 |
| --- | --- | --- |
| `S4-MUB6-MODELS` | 双向完整基/列/酉表示；具体精确三基复用；真实四基去相位 | 对新组合核完整类型、真实消费者与来源边界；不把父上界定义当证明 |
| `S4-MUB6-SEED-COVER` | 同H seed抽取、全U(2)闭bins、精确seed框架 | 全部合法seed的有限闭覆盖，圆周接缝/重复/gap并列/退化和近似中心认证 |
| `S4-MUB6-STAGE-A` | 方向代数、polar、真实Taylor、条件z与同见证L | 从实际comparison方程构造20×13 Jacobian/余项；可靠可执行单元检查；一个真实非零宽度接受实例 |
| `S4-MUB6-REFINEMENT` | 保根收缩和闭分裂检查器可复用 | 对完整来源记录证明coarse/mid/fine/fallback不漏解、批半径运输与所有未决去向 |
| `S4-MUB6-STAGE-C` | ONE共同source/displacement、十二标签、两O六团/36跨U边的条件消费者 | 全部候选球覆盖、同源保边及真实可执行图排除；cap/失败不得当排除 |
| `S4-MUB6-GLOBAL-CERTIFICATE` | Record/batch/fallback格式审核、条件原题消费者 | 可靠算术检查器实际接受所有源与全部最终分片，闭合任意四基上界；原样复跑另需固定程序/机器证据 |
| `S4-MUB6-LOCAL` | 精确T0及显式邻域、两个柱、Sun48域连续几何 | Sun指定H全部候选→48域；2012未覆盖T1/分类/constellation保留；局部路线不作为全局必需前置 |
| `S4-MUB6-ALGEBRAIC132` | 无损132环境坐标、完整Gram/交叉约束及耦合叶 | 完整代数反证或实际全根接受证书；不是朴素逐元素穷举默认方案 |

当前主路线依赖为 MODELS→SEED-COVER/STAGE-A→REFINEMENT，加上MODELS→STAGE-C，二者汇入GLOBAL-CERTIFICATE；父`S4-OPEN-MUB6`依赖MODELS与GLOBAL-CERTIFICATE。LOCAL和ALGEBRAIC132保持独立备用终点，不强加成主路线必需依赖。若备用路线真正闭合全域，将有据更新依赖图，原四基终点不变。未准备入库时不填验收事实、父complete或LEDGER。

### 下一轮首个实质研究目标

优先接真实comparison方程的Jacobian与同一单元的可靠余项，然后完成一个有正排除余量、非零宽度的真实接受单元：生成→精确/保守检查→整个单元排除。不能用中心点、all-ones小盒或任意矩阵支持测试代替。先检查界是否锋利、中心框架能否认证、覆盖细化规模是否可控，再扩大到seed全覆盖/B/C和全域接受。失败返回最小数学障碍及改变的路线，不继续堆通用helper。

Sun可低成本检验公共检查器，但不设“先完成Sun才研究全局”的强制依赖。原档案检索只有新材料/新证据时再展开；原件缺失阻止原样复跑，不阻止按固定几何独立重建，也不说明原论文错误。

## 4. 当前残余题与接回原题

| 残余 | 输入与所需结论 | 可复用前置 / 缺失桥 | 接回方式 |
| --- | --- | --- | --- |
| 132坐标全域不可行 | 完整 `ReducedHadamardSystem132`；证明没有任何 P/Y/Z | 已证无损等价、闭根界及耦合叶规则；缺实际全部单元接受证书或完整代数反证 | `fourBasesExist_iff_linear132` 的反向必要蕴含给 `¬FourBasesExist` |
| Sun 源全相位覆盖 | 该真实 Hadamard 的静态包围；全部共同无偏相位解落入48large域 | 已证完整连续域几何、实际相位表示、导数与包围解释器；缺完整接受树及有限实例认证 | 仅得包含该源的 no-third/no-four；仍须覆盖其余所有源 |
| OpenAI 原全局核验 | 固定原件、机器合同及完整 seed/A/B/C/fallback 档案 | 已核部分数学桥；缺七 C++、原 `proof_run.py`、extraction、完整执行档案与指令级舍入/编译证据 | 核原完整覆盖及所有未决记录的去向，再接其任意四基消费者 |
| 全域精确替代 | 对任意合法第二基的可靠证书与全覆盖 | 局部/条件检查器可复用；缺全域生成、验收与声称的总资源证明 | 这是一条独立实现，不称原样复跑；完整消费者仍是原始四基量词 |

没有证据支持把原题整体改写成只剩 Sun 参考邻域、固定 T0 或一个条件接口。缺原件只阻止原样复跑，不证明原论文错误，也不排除独立实现；不存在已核的专项补发时间表。

## 5. 来源登记、归属与后续研究入口

原件及固定身份边界见 [sources](sources/README.md)。2012结果留在 Papers，不能因 QuantumAtlas 身份服务失败搬到 Foundations/OpenQuestions 绕门禁；其真实统一身份、metadata 与论文规划仍须补齐。没有造 `qa_`、没有预填整篇 coverage。

六个Sun图/有限表/中心模块、两个OpenAI Stage C模块及其专用共享PhaseEnclosure辅助按归属保存在各自Papers目录，避免Papers反向导入问题层；独立的132表示、替代算术/覆盖算法等问题专用接口留OpenQuestions。两篇源论文的统一身份、逐标签完整合同及coverage审阅仍未收齐，**不以这些部分/条件性结果声称任何一篇源论文已经 formalized**，也不能以目录或注释替代登记。

正式代码、公开 FQN 与原冻结语义保持；问题代码可依赖 Papers/Foundations，反向导入禁止。严格 Tests 全部在 [verification/Tests](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)，不再依赖本机研究图脚本。未来吸收须按逐 G 全 binder、实际消费者与公理闭包核验当前组合，论文准入、全局 unit 完整性和完整验证各自满足；辅助成果不能令父 unit complete。未完成清单继续保留，不登记不存在的 LEDGER 合入事实。

下一轮从上述残余及各路线的实际接口恢复，不重做已有三基、固定 T0、48行算术或局部 scalar helper 来代替全域进展。C02 的稀疏 Newton 草稿是 [另一问题的初步材料](../qsp-newton/README.md)，不计入 MUB 数学覆盖。

### 603:G32: a real signed-seed Stage A filtering consumer

[Signed-seed cells](routes/signed-seed-cells.md) connects the existing G53
polar/cell generator to an executable filter for the actual center
`a=-1,b=c=(1,1,-1,-1)` and the closed nine-phase ball `Σs²≤(1/32)²`.
Explicit kernel frames and canonical inverse `G=C/4` provide all center
certificates, with exact inverse norm `1/2`. Paired comparison entries
`-1/2±(√6/2)u` eliminate their cross term; comparison distance≤1/8 to a
flat block forces `|U00|²,|U01|²≥11/32`.

For `N=256` every actual completion is covered by a surviving mixing index
`24≤jt≤39`; the other 48 mixing bins are rejected for all three remaining
angles. No comparison-distance or chosen-cell premise is supplied by hand.
This is 48/64 of one local grid's mixing indices, not a global percentage.
The strict nonzero-displacement fixture is retained rather than rejected.

This closes one genuine positive-width screening-and-retention instance.
General-center certificates, the actual 20×13 Jacobian, complete seed
coverage, B refinement, C compatibility and the final global certificate
remain necessary. The new local result does not claim a new MUB bound or
an improvement over the original full algorithm; its sign symmetry needs
certified defect terms before it can become a general-center filter.

### Signed seed 的有限中心收缩（603:G33）

[完整推导](routes/signed-seed-finite-centers.md)利用实际comparison的四个相关2×2块，
将全flat残差写成 `Σ[9(|Uij|²−1/2)²+6(Re Uij)²]`。真实flat A 的Frobenius
距离≤z给残差≤`(2+z)²z²`，并推出U距某个`±i/√2`符号矩阵≤`(2+z)z`。
当后者<1，酉性和Neumann判据排除奇异符号，最多8个固定中心；精确flat情形给
`exact_flat_comparison_iff`的双向有限分类，而非假设相位离散。

`actual_source_covered_by_eight_centers`消费G32同一实际H/九相位闭球
`Σs²≤(1/32)²`及全部Gram/flat匹配，给真实D块进入8个固定comparison中心的
闭半径`(8+17√6)/64`。此半径约0.776，明显比原midpoint的1/8更粗；有限中心
数与覆盖半径之间存在代价权衡，尚无同输入的总搜索加速证明或全域改进声明。
真实非零位移实例被保留；实平衡U的能量12例严格区分新相关约束与旧mixing
必要下界。八个邻域没有被排除，Stage C仍须验证共同源下两个额外基的兼容性。

公开实现：`SignedSeedFlatEnergy`、`SignedSeedFiniteCenters`、
`SignedSeedFiniteSourceCover`；消费者`Tests.MUB6SignedSeedFiniteRegression`。
这既不覆盖其他seed，也不完成4-MUB否定；新颖性不能仅由形式化或参数化改写推出。

### 603:G34：绕开四角度 midpoint 的 signed 局部补全界

[无网格 polar 与八中心路线](routes/signed-seed-grid-free.md)从真实 H
的 PSD/trace、同一 seed 位移及三块 Frobenius 正交分解，
在连续 polar V 处给下块距离 <1/16；小残差下按全部四个
U entry 做共同符号舍入，保留真实酉性和8中心的闭覆盖，
最终 `actual_source_grid_free_eight_centers` 给整个闭
`Σs²≤(1/32)²` 的实际 H 以严格下块距离 <1/4 进入其中一中心。
同时消费 G32 的非零位移合法 Hadamard。
这改进的是本仓上一版 G33 下块半径 ~0.776，
不是一个四基排除、全-H Stage C phase Record，亦无经核同输入
加速/新颖性；完整 seed/B/C/全域证书义务保持。

## 6. 既有成果吸收与未验后继的保存

[吸收清单](absorption.md)按完整模型、无损归约、已知固定实例、
条件检查器、融合seed几何与G32–34局部覆盖分组，不变更原题量词。
通用已证代码保持现有数学归属；`MUB6AbsorptionRegression`补足G32/G33
全类型绑定，原非零位移与边界回归继续保留。
[完整矩阵半径草稿](routes/grid-free-full-matrix-draft.md)与
[历史复现材料：有限精确验算](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/experiments/no-grid-exact-checks.py)保留后续可恢复论证；
更强完整H距离、相位Record与Fourier运输未计为已证成果。
吸收准备、当前完整门禁、真实来源登记、独立审阅及最终合并分别记账；
任何一项缺失都不关闭原始全域排除或冒称论文完整核验。
