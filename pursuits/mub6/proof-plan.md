# MUB6：当前数学状态、已证转换与残余题

2026-12-03 的[接手 prompt 和源码快照](HANDOVER.md)记录已验范围、未完成的构建与恢复入口。

## 1. 原始命题与成果类型

对任意 `B : Fin 4 → Fin 6 → QState (Fin 6)`，原模型 `Qatlib.MUB.IsFamily B` 要求每组是完整正交归一基，且每对不同基的全部 36 个平方重叠都恰为 `1/6`。终点是 `¬ Qatlib.MUB.FourBasesExist`，再结合精确三基存在性给出 `N(6)=3`。不限制第二基为 Fourier/Karlsson 族、候选为乘积态、相位为离散集合，也不容许浮点容差。

本研究是已发表完整证明主张的独立核验与形式化，不是已认证的首次数学解决。OpenAI 固定预印本声称在指定机器算术、编译器及完整计算条件下完成全局排除；公开 Lean 的 Fourier/五基端点范围更弱。两者不矛盾，较弱 Lean 也不推翻原论文。**本包尚未闭合任意四基上界，缺 Lean 或缺公开执行包也不认证该数学问题仍无人解决。**

题目与完整合同分别见 [题目卡](../../questions/mub6.md) 和 [card](card.md)。本页是唯一详细当前数学快照；路线文件保留各桥的推导，不作为另一份进度数据库。

<a id="kernel-atlas"></a>
### 首球连续叶的整数单列筛

对一个格的五个自由坐标，固定前三个数字的四项复数和与后两个数字的两项和可以跨格复用。把发布的舍入中心 `Pc` 取到最近的 $1/576$ 周期，用已验的 576 阶相位表作整列求和。若存在真实连续无偏向量，则整数和的模除以 $10^8$ 后与 $\sqrt6$ 相差至多 $2\pi(5a+\sqrt6\,r_{\rm col})+33/1000$。其中 $a$ 是格半宽；最后一项一次性计入六个中心坐标量化误差和查表误差。严格越出外包整数带的格整片排除，等号保留。[核验判据](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCCyclicColumn.lean) · [完整上游连续叶结论](formalization/joint/MUB6Joint/CyclicColumn.lean)

[逐项整数重算及原程序对照](experiments/check_seed0_cyclic_columns.py)重现原细分摘要 `e7aa1b9cf4c8ae04`。按原程序每一级真正访问的格计数，结果如下。同一格不会在该级重复计数；统计中的各级已经使用原程序的上一层幸存集合。

| 细分数 | 访问格 | 单列整数筛排除 | 原程序最终保留 |
| --- | ---: | ---: | ---: |
| 12 | 248,832 | 177,521 | 8,634 |
| 24 | 276,288 | 187,140 | 6,413 |
| 48 | 205,216 | 73,694 | 7,224 |
| 96 | 231,168 | 16,705 | 21,277 |

四级重放中的 455,060 个整数标记全部落在原程序同级单向量筛的排除集内。[四级连续排除定理](formalization/joint/MUB6Joint/Seed0Levels.lean)把每一级的真标记送入作者的 `LeafRej`，对整片闭格及全部容许扰动成立。第一级的 177,521 还通过了 Lean 内核的完整枚举。其余三级的上述计数来自固定输入的独立程序重放。[逐叶结论](formalization/joint/MUB6Joint/FirstLeafCases.lean)把四级整数排除和原保留表的连续标签结论写成作者要求的析取，只对两者均未覆盖的叶子保留排除前提。

[位打包定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCPackedColumns.lean)用 $2^{64}$ 进制的每一位存放一个后缀的平方模，证明位 62 的标记与普通整数筛逐项相等。[统计定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PackedCounts.lean)对同一个 `rejectedAt` 给出总数。锁定 Lean 4.35、每个 Lean 进程单线程，打包版完整计数模块用时 111 秒；同机逐格核验的 12 个分片构建用时合计 1,341 秒。这里记录具名模块耗时，未计依赖构建、排队和缓存恢复。两次独立核验的完整计数均只用三条标准公理。

### 首球的完整整数叶树候选

在第 0 个种子上，[有见证的叶树重放](experiments/check_seed0_hinted_cover.py)使用作者的直接、标量与切向整数检查器。中心采用发布记录的 36 个精确弧度有理数，144 个切向系数在共同分母 $2^{62}$ 下精确表示。四个半径覆盖原记录；法向、列与全矩阵半径还包含换心所需的 $8.95\times10^{-17}$ 周期。64 位中心表给出残差 $73/2^{40}$。由原版 `E0K.opnorm_sound`，[真实中心算子范数定理](formalization/joint/MUB6Joint/HintNorm.lean)在 Lean 中对每个复向量证明 $\|Qz\|_2\le(1+10^{-9})\|z\|_2$。

这棵树四级分别访问 248,832、262,272、212,160、278,592 个格，计 1,001,856 个。每个被排除的格都能在整数比较中重放。进入末端处理的 26,001 格中，21,090 格也出现在原程序保留表，另有 4,664 格能进入现有 741 个标签。233 格使用[额外切向见证](notes/seed0-extra-tangent-hints.json)。最后 14 格继续细分，13 格各分为 32 片，第 14 格的一个孩子再分为 32 片。479 个子格均找到含有整个连续扰动球的标签。10 个父格使用了多个标签，因此正面覆盖命题必须在子格上表述。两棵树采用的整数判据和访问集合不同，计数各自独立。

144 个分片按源序写出方向、终端地址、标签与细分见证，合计摘要为 `e3e6e322509778b7306dc7f0d8c1811abd3ba471d122c2c0f82792f08cf5feb7`。原始整数镜像、额外 233 个方向的整数比较及 479 个子格的有理数覆盖均已独立复算。Lean 内核现已验证这 14 处实际细分。[闭子格覆盖](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0RefinedCover.lean)对每个父格内的任意实点找到子格，核过 479 个具体标签半径；[连续几何定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageCRefinedLabels.lean)给出整数绕数、公共相位和整个子格扰动球的范数界。[作者接口下的保留叶定理](formalization/joint/MUB6Joint/FirstTerminal.lean)对原保留表的 21,277 个地址给出实际图标签，对每个容许的实扰动直接证明原版 `InLabel`，并验证全部 741 个标签半径小于 1/10。[4,664 个附加末格的具体归属](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0HintedLabels.lean)已由同一内核逐项验证。[原版连续消费者](formalization/joint/MUB6Joint/RefinedTerminal.lean)进一步把这 4,664 个格和 14 个细分父格接入 `InLabel`。每个细分父格中的实点先选子格，再获得该子格上对全部容许扰动成立的标签结论。原检查器的首球相位表、中心相位与五个坐标树已用锁定 4.35 编译通过，具名数据模块分片构建耗时 78 秒。这棵整数树在原始弧度中心计算，最终可用 `FirstBall.of_stage` 连接。首球的 `StageCCert` 仍需要在同一个 Lean 类型中绑定中心、四个半径、已核验的算子范数、完整方向流与全部图边。[复算入口](formalization/joint/README.md#seed-hints)

[单流导出与复验](experiments/export_seed0_native_hints.py)将附加方向插回源递归实际消费的位置，每个末端标签带原图索引或 14 个细分父格之一的索引。144 个分片共有 326,422 个提示词，SHA-256 为 `4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203`。独立回放直接沿固定的上游递归检查每个词、地址和标签。访问分解是 675,434 个直接排除、108,970 个标量排除、167,919 个原切向排除、233 个附加切向排除、23,532 个继续向下的内部格、25,754 个普通末格和 14 个需额外细分的末格。[标签索引与细分索引的可靠性](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0HintOwner.lean)已由 Lean 内核证明。

[切向筛的连续分片定理](formalization/joint/MUB6Joint/FirstHintedSlab.lean)已将一整个分片接入作者的 `subL_sound`。第一、第二个自由相位分别在 $[11/12,1]$ 与 $[1/6,1/4]$，其余三个自由相位取遍 $[0,1]$。对每个归一化实点，Lean 给出一个覆盖它的闭格，并证明该格对具体外半径内的所有容许扰动成立原版 `LeafRej`。此片遍历首层 1,728 格、第二层 544 格，读取 53 个提示词，其中 29 个一般切向排除、7 个标量排除，17 个继续细分，最终无需标签。四级标量和切向参数比较 `T2ParOK`、有限遍历及连续消费者均通过锁定 Lean 4.35 的公理审计。

[完整连续叶覆盖的归约](formalization/joint/MUB6Joint/HintCover.lean)已把首球全部相位的叶覆盖化为恰好 144 条具体整数检查。给定这 144 条成功的回放，原版 `topL_sound` 对任意归一化相位向量都给出覆盖它的闭格；该格为全扰动排除格，或其整个相位扰动球都落在某个原图标签中。[终端处理](formalization/joint/MUB6Joint/HintOwners.lean)在同一证明内处理普通标签和需细分的父格。这条全称归约和单分片版已经通过内核。[混合分片 (10,5)](formalization/joint/MUB6Joint/Seed0Native/Slab10_05.lean) 的 994 个提示也已在内核按源序重放，含 37 个普通终端标签、2 个细分父格与 2 个附加切向排除。[混合分片的连续定理](formalization/joint/MUB6Joint/FirstMixedSlab.lean)对第一、二个自由相位分别位于 $[5/6,11/12]$ 与 $[5/12,1/2]$ 的所有实点给出了上述排除或标签结论；其余三维取遍 $[0,1]$。两个实际分片的连续结论均已通过 Lean。

[分片 (0,6) 的整数证明](formalization/joint/MUB6Joint/Seed0Native/Slab00_06.lean)进一步覆盖了一个含 3,557 个提示词的密集分片。按原遍历顺序切分，在每个边界保留实际剩余的提示列表，分别证明局部调用恰好返回下一个列表，再依次组合成原版 `subL = true`。同一证明在联合工程的 `SplitFixed.checked` 下用时 430 秒，公理闭包仅含三条标准公理。导出器逐字核对全部 144 个分片的输入后生成全量 Lean 证明源，全量回放另计。

[同一输入上的首球定理](formalization/joint/MUB6Joint/HintBinding.lean)已在联合工程内核通过。它逐项识别整数叶树的 36 个弧度中心与 144 个切向系数，并验证四个外半径支配首球的实际扰动半径。因此，在该叶树的具体输入上给出原版 `StageCCert` 后即可构造对应的 `SeedBallCert`。每一个较小扰动的列界和全矩阵界都随之传入排除证明。该构造器的公理闭包只有三条标准公理；全体分片与图边的有限核验仍需完成。

[首球的原版证书构造](formalization/joint/MUB6Joint/HintedBall.lean)已在联合工程内核通过。给定这 144 个分片的整数检查、741 行的物理删边证明及源图着色，`HintedBall.original` 直接产出 `NoFourMUBs.SeedAtlas.SeedBallCert`。其中已构造原版 `StageCCert` 的连续树、逐叶分类、标签半径、两种物理边与无双团字段。该定理的输入中已没有待构造的 `StageCCert`。[实际四基排除的首球定理](formalization/joint/MUB6Joint/FirstBallChecks.lean)已在联合工程中直接使用原着色。给定全部分片和物理行的两项有限核验，任一位于发布椭球、满足原匹配条件的 Hadamard 矩阵都不能扩展为四基。其公理闭包只有三条标准公理。

### 其余种子的精确输入网格

[全图谱分母检查](experiments/check_atlas_dyadic_grid.py)从固定的发布证书解析全部 2,775 个种子。99,900 个弧度中心系数都能精确写在 $2^{-68}$ 网格上；399,600 个切向框架系数都能精确写在 $2^{-70}$ 网格上。中心有 29 个种子的 30 项、框架有 2,123 个种子的 4,167 项需要超过 60 个二进制小数位。后续可以让检查器共享分母 $2^{70}$，保留每个发布系数的原值，或按种子使用最小精确分母以缩短整数。这个结论只涉及有限输入的表示；每个种子的几何界与排除证书仍须各自提供。

### 2,775 个中心的统一算子范数判据

在所有发布种子上，36 个弧度系数都满足 $|P_{ji}|\le4$。取 Taylor 展开的前 26 项，实、虚分量舍入到 $2^{-34}$，每个相位的复误差由 $2\,4^{26}/26!+2^{-34}\le 3/2^{35}$ 控制。[全种子检查器](experiments/check_atlas_center_norms.py)以整数计算舍入结果和每个 $6\times6$ Gram 矩阵；在作者的 `e0OK` 判据中，所有种子均可使用同一个 $e_0=2^{-27}$。因此所需的算子常数可统一取 $1+10^{-9}$。这里使用的残差界比首球专用的 $73/2^{40}$ 宽。

26 项的整数 Horner 求值与作者 `kbins.cis_round` 正向有理数递推在全部 99,900 个相位上逐项重放，原序相位表及其 Gram 平方和的共同摘要为 `7c7934b82b0e939bb26538a79b55ba376707b9becda09024e67c6ba78b815f89`。压缩表中 Gram 平方和最大的种子是 410。以上是全量精确算术复核；[第 410 个中心的具名 Lean 定理](formalization/joint/MUB6Joint/CenterNorm/Seed0410.lean)已在内核直接调用作者的 `opnorm_sound`，对每个复向量证明同一个算子界，公理审计通过。111 组中的第 16 组已在内核逐个验证种子 400 至 424 的全部 25 条中心残差，耗时 142 秒，其余组另计。这个常数只用于中心算子，一整球的 C1 相位包络另需证明。

### 全部 2,775 个椭球的严格性判据

在每个种子的原半径与四维框架上，四阶 Fourier–Taylor 展开给出全椭球上的 `seedR > 1/2` 精确算术界。最小下界约 0.52991，在原序 2728。计算计入 1,042 个实模式的舍入误差及五阶余项。全部 2,083 个 Laurent 系数由第二种整系数多项式算法独立核对，六个真实种子的张量还用直接频率求和复算。另一位复核者独立解析原文件，并在 2,775 个椭球上用 Gram 矩阵的张量幂复算全部端点，得到相同的 SHA-256。Lean 已验证源判别式的 Laurent 求值公式、把角度写成中心和框架位移的字符恒等式，以及从四阶矩推导整球下界的定理。2,775 条最终有理数端点的严格比较均通过内核，含第 2,728 条的全表最小性。全体种子的字符、张量与源参数还需在内核接合。这项结果针对 C1 的严格性分量；匹配分支和相位近似误差仍有各自的义务。[公式、结果和复算命令](routes/whole-atlas-discriminant.md)

### 用 Fourier 邻域代替部分逐球排除

固定发布相位中心、切向和法向预算后，精确算术及独立核验确定，2,775 个整仿射包络中恰有 97 个可借助行列置换、重新定相和整数绕数落入 SC175 的 $7/40$ 邻域。其余 2,646 个中心已在邻域外；另有 32 个中心可达，但完整包络中有明确外点。对入选种子，接通 C1 和允许替换局部排除证书的全局接口后，可共用已有的 Fourier 四基排除。[包含证书、外点和接合条件](routes/fourier-seed-enclosures.md)

### Fourier 球的法向 Jacobian 下界

发布证明给出的 Fourier 中心最小正奇异值为 $\sqrt{3}$。为将它填入 Fourier 边界球的 `hσF`，我们在 $6\times6$ 个相位坐标上使用六个一维实 Fourier 波的张量积。每个波可用整数表示，36 个一维投影的分母都整除 144。记 $G=2J^\top J$，其中 $J$ 对 15 个不同的行对取内积的一阶实部和虚部。[逐项复算](experiments/check_fourier_normal_spectrum.py)直接从这些行对构造全部 1,296 个矩阵元，验证 $G$ 的特征值 $0,6,18,24$，重数依次为 $15,4,12,5$。[发布证明中的谱与归一化](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/PhaseCover/theorems/XS_edge_side_orders/XS_transfer_no_sides/reference/W_REPORT.md)

[Lean 矩阵分解](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierNormalSpectrum.lean)逐项证明 $144(G-6I)$ 的秩一展开，再对任意与零模正交的实相位扰动 $v$ 推出 $6\lVert v\rVert_2^2\le v^\top Gv$。[水平空间的零模分解](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierNormalDirections.lean)进一步证明，行和、列和为零时，仅须去掉四个指定的切向波就能应用该下界。接回发布代码的 `outNorm (Jac F6phase ν)` 仍需确认其复相位、行对计数和归一化。这个下界用于 Fourier 球的法向部分，完整的边界图及邻球转移仍有其他字段。

### 首球 Stage C 的实际边证书

2026-12-03 从原 [构建 #18891](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18891) 取回第 8 至 15 批的具名内核回执，接在 #1941 的前八批之后。原序前缀现为 `[0,494)`，合计 121,771 个不同标签对。八批新增的 100 个生产模块逐字节匹配固定验证输入，16 批回执的前驱摘要连续，212 个项目输入与研究树逐个 SHA-256 一致。[前缀及对象摘要](notes/seed0-pair-rows-named-prefix-18891.json) · [第 15 批真实消费者](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PairRows/Batch015.lean)。[原始图接口](formalization/joint/MUB6Joint/GraphEdges.lean)已将每个核过的物理标签对送入原版 `EdgeOExcl` 和 `EdgeUExcl`，并将五色障碍送入 `NoTwoCliques`。剩余行与完整连续叶树的拼接仍是阶段 C 的独立义务。同一运行的第 16 号批次曾切换到另一台运行机，启动阶段缺少第 15 号批次缓存的成功回执。前 16 批均有各自的具名编译对象和摘要；后续行按新取得的实际回执单独计数。

第 16 号批次随后在本机受监督的 Lean 4.35 构建通过。14 个原序行模块覆盖第 494 至 507 行，批次汇总模块一并成功。15 个实际输出及所有传递项目源均已核对摘要，新增 7,007 个不同标签对。结合远端已验前缀，现有 17/35 批、508/741 行、128,778 个不同标签对。[本机接续回执](notes/seed0-pair-rows-local-continuation.json) · [第 16 号批次汇总](../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0PairRows/Batch016.lean)

第 17 至 22 号批次已在本机通过，覆盖 508 至 591 行。和前面各批取并集后，已验证 **23/35 批、592/741 行、174,936 个不同标签对**。[本机批次记录](notes/seed0-pair-rows-local-continuation.json)

### Tao 特殊点的原格到连续分类

原图谱的完整记录数组为空，Tao 另有独立记录。按这一布局，需要把 Tao 的真实列向量分类接到四基排除。24 等分层的原序第 8 至 11 号批次已在本机续验，新增 98,304 个候选与 1,152 个模板索引。连续已验范围分别达 294,912 个候选与 3,456 个模板索引。48、96 等分的全量连续分类仍待接合。[Tao 续验与冻结输入](notes/tao-original-refinements/README.md)

### 首球两侧的复根与证书输入

在原始首球的每个参数上，[两侧根定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasMatchedRadicals.lean)由同一个物理相位代表实现右根 $2T_B=\chi-i\sqrt R$ 和下根 $2T_C=\chi+i\sqrt R$，同时保持发布的相位误差界。证明从实际侧块的 Gram 方程推出实部，将虚部平方与判别式相连，再用两侧符号选根。[独立消费者](../../verification/QatlibOpenQuestionsTests/MUB6ReleasedMatchedRoots.lean)按两个等式的完整类型核验，Lean 4.35 公理闭包仅含三条标准公理。

[输入核对程序](experiments/export_first_hc1_input_check.py)从固定 SHA-256 的原证书直接读第 0 条记录，校验正向、四维和水平规范。生成的 Lean 等式逐项核对 4 个种子坐标、16 个框架系数、36 个中心相位、144 个切向系数、半径与相位误差容限，202 个有理数全部通过内核。切向数组的源顺序为矩阵行、矩阵列、参数。

### 原始首球的 C1 字段

[首球适配](formalization/joint/MUB6Joint/FirstSeed.lean)直接用上述两个复根等式构造发布定义的 `MatchedO`，给出 `RepO` 中的单位行列相位，并证明重编号前后的 Frobenius 误差相同。用[字段提取程序](sources/no-four-mubs/first_hc1_projection.py)从固定上游归档读取 `SeedBallCert.hC1` 字段原文及相关定义后，同一份适配在 Lean 4.35 上编译通过。末端定理 `released_field` 对原椭球内全部参数成立，整数绕数矩阵取零，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。该检查覆盖原始第 0 条记录的 C1 字段，整条 `SeedBallCert` 还需要 Stage C。在[联合工程](formalization/joint/README.md)直接导入完整上游 `NoFourMUBs.SeedAtlas.Cert` 的具名构建也已通过。Lake 报告 9,245 个任务（含缓存），实际编译了上游 `Cert` 与 `MUB6Joint.FirstSeed`，`first_hC1` 的公理闭包仍为上述三项。

### 从同一组发布输入回到首球排除

[首球构造器](formalization/joint/MUB6Joint/FirstBall.lean)把唯一剩余的参数写成原始第 0 次 Stage C 计算使用的 `StageCCert`。坐标框架可逆，四维切向在六个物理列和全矩阵的实际范数均受发布阈值控制。原程序将中心逐项舍入为 `Pc`；[换心误差证明](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstRoundedCenter.lean)用 π 的二十位有理夹逼，给出 $\|P/(2\pi)-P_c\|_F\le 8.95\times10^{-17}$。[四个半径的核验](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstRecordFrame.lean)表明原程序向外舍入的法向、列与全矩阵半径都能吸收该误差。变换后的扰动保持总相位相同，故每个连续叶排除和两种删边都可在相同的物理矩阵上使用。输入重放已覆盖 202 个 C1 有理数以及记录的 36 个舍入中心项、两个范数阈值和四个半径，合计 244 项。完整联合目标 `MUB6Joint.FirstBall` 在 Lean 4.35 通过，Lake 报告 9,248 个任务（含缓存）。`of_stage` 与 `excludes_released` 仅依赖三条标准公理。首球连续 Stage C 实例仍未构造。

### 2026-12-03 首球的完整物理相位见证

[首球定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstPhysicalWitness.lean)量化原半径内全部四个实参数，给出严格性 $R>19$ 及同一个实际相位矩阵。其去相位代表逐项单位模，满足 $HH^{†}=6I$、指定左上块和右正下负的方向条件；单位行、列相位把它还原成原矩阵，相对发布中心与切架的 Frobenius 误差严格小于发布容差，整数绕数可取零。证明用同一法向管中的唯一性识别中心附近的物理解，再把三十个实 Gram 条件解析延拓到闭球。[物理延拓](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstPhysicalEnvelope.lean) · [独立量词与公理检查](../../verification/QatlibOpenQuestionsTests/MUB6FirstPhysicalWitness.lean)

三份严格消费者在锁定 Lean 4.35 的同一次具名构建中通过。该定理采用 OQ 的 `Fin 6` 坐标。上节原字段检查还核验了转到 `Fin 3 ⊕ Fin 3` 的矩阵重编号。首球的逐图 Stage C 与全域证书各有独立义务。

### 2026-12-03 首球整域的实际 21 维法向解支

[完整实例](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstTubeInstance.lean)从发布的水平和垂直根管中取得物理中心，在第 0 个种子发布的整个四维参数球上构造 21 维法向方程的解。解在闭球上连续、在内部实解析，法向范数严格小于 7/2500。径向 Taylor 余项与一致雅可比界使用了同一个中心和同一个法向管。[严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedZeroNormalGraph.lean)直接指定原始参数半径、法向半径和实际方程，并核查实际定理的公理闭包。随后利用唯一性识别原始物理解，再把全部 Gram 方程、侧签名及相位误差延拓到整球，得到了前述 C1 字段。

### 2026-12-03 首球的真实三阶导数与径向余项

[真实三阶导数](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicPhysical.lean)将固定中点预测与 21×64 表在同一四维方向上的作用严格等同。结合谱界 3 和实际中心扰动界 143/1000，得到发布双侧根管内物理中心在任意单位方向上的三阶导数范数至多 3143/1000。[径向 Taylor 定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstRayResidual.lean)由此控制原参数半径内的整段射线，另使用四、五阶导数界与中心行正交。上述模块均已在原生 Lean 4.35 具名构建中通过。下节保留首球 C1 闭合之前的分阶段记录。

### 2026-12-01 至 12-02 的全域证书重构

第 0 个种子的三阶系数已从论文原始中点和两阶坐标架逐项核准。30×64 个未投影系数与 21×64 个经原左逆投影的系数，以及两张整数表之间的 216 倍尺度关系，在两次独立的 Lean 4.35 内核重放均通过。21×64 实矩阵已有算子范数上界 3；还须把该有序张量在同一实际物理方向上的作用与中心预测的三阶导数对齐。[原始系数和投影](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstCubicSource.lean) · [精确输入与验证范围](notes/seed0-cubic-predictor-proposal.json)

在每个单位方向 (p) 上，原正规左逆、真实中心及真实坐标架给出的三阶导数与论文中点候选之差至多 (143/1000)。把同一候选逐行写成已核 (21×64) 矩阵作用于 (p⊗p⊗p)，即可由三角不等式推出 (3+143/1000=3.143<3.2)。此处还须识别三项二阶混合量与一个纯三阶量的行差、复数实虚两通道和原投影；变换必须在同一方向和相同的坐标顺序内完成。原始行导数的差估计已得到 (28/5)，接入整个正规映射还须识别其 Fréchet 导数和原点恒等作用。候选更大法向管的自映射和相位裕量与原 (0.406) 收缩率分别保存。[真实三阶与中点扰动](experiments/first-hessian/cubic-gap-verification.json) · [行导数和全管剩余接口](notes/seed0-direct-row-variation.json) · [具名接续与精确源清单](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18973) 同一对真实中心已被直接代入定向图，Lean 核准只用该图原参数下的一致雅可比与一致残差，就得到原预算、正确参数读数和两侧定向。[严格定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstGermEnclosure.lean) · [实际回执](notes/seed0-published-flat-germ.json)。

冻结的最终判据是：六维复空间的完整、两两互无偏的正交基组数集合以 $3$ 为最大元，最终 Lean 定理没有证书参数，公理只允许 `propext`、`Classical.choice`、`Quot.sound`。已有的 `three_complete_bases_exist` 给出可达下界。Cárdenes Wuttig–Tindall 的 `EdgeXFinal.no_four_mubs_seed` 需要实际的 `EdgeAtlasCertificate`。原版 Lean 4.33.0-rc2 本地单作业重建成功，原定理与四酉矩阵消费者都只使用上述三条标准公理。其官方 `leanchecker --fresh` 已从空环境重放全部导入逻辑声明并返回 0。原锁下直接表述完整复正交基最大元的 `greatest_complete_three_of_certificate` 也已通过严格公理审计。[原版空内核回执](sources/no-four-mubs/native-global-verification.json) · [精确三基](../../QatlibOpenQuestions/OpenQuestions/MUB6/BasisColumnsBridge.lean) · [固定的上游证明、构建环境与消费者](sources/no-four-mubs/README.md) 2026-12-02 对完整正交基最大元的原锁消费者 `RecordFreeMaximum` 也已从官方空内核环境重放整个导入图，真实退出 0，4,143 秒、1 核/8 GiB。它包含三基下界与两种条件性最大元，证书中的物理几何依赖仍在定理类型中。[最终空核回执](sources/no-four-mubs/native-recordfree-fresh-retry-verification.json)

以下是 12 月 1–2 日的阶段记录。此后首球的原始 `hC1` 字段已闭合，全域仍有 2,774 个种子需要各自的包络证明。原程序对这批输入采用了整球区间法，其回执 `c1_boxes` 全为 0。内核要在这些实际数学输入上重建各图整椭球的相位误差证明。第 0 个种子的中心唯一根、一个严格子球、全原椭球上的判别式 $R>19$ 各有内核回执；其闭中心域的相位中心误差已核到 $1/7500$，切向架误差已核到 $1/4000$，保守标量判据也已通过。对真正的 21 维投影残差，Lean 已把沿线五阶导数界接到带有完整阶乘的 Taylor 界，并从统一正规导数与残差界导出连续到闭球边界的解析解支。按发布式 $V M_\theta+X Z_1$、$X Z_2$ 参数化，并给定两组统一估计、局部分块完成和列出的中心与切架误差时，Lean 已在同一支相位图上证明整个闭球的 Hadamard 恒等式、四个真实种子相位及严格包络。在原 0 号参数、原半径和原四向切架上，同一支相位的规范化矩阵已通过双侧方程及 $R>19$ 接到两侧定向，给出正、负签名和全零绕数。[同一支解上的定向包络](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSignedEnclosure.lean) 论文程序对扰动使用直接行差。整球锚点现有这一约定下的独立严格端点 `SourceEnclosure.published_enclosure_anchored`：源正规方程等于物理 Gram 乘以固定的中心相位，投影残差及整个导数采用同一约定。原先相对于首列的版本保留自己的估计。首球实际张量、整段导数估计和底块单位模仍须实例化。[首球逐项证明与余量](routes/seed-zero-full-radius-strictness.md) · [同一物理图的严格包络](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceEnclosure.lean) · [固定输入的具名复核与接续](notes/first-physical-enclosure-named.json)

第 0 个种子已另行在发布程序的直接行差坐标中严格验证。对每一对水平与垂直中心管内的参数，真实切架的算子范数不超过 1.000222。用同一个法架和真实左逆，将 480 个二阶行残差的原序、真实中心权重及每个实方向的误差接合后，得到原闭球上 $\|XZ_2[p,p]\|_F\le 1.319 r^2$。同一直接投影的闭球图已使用这些真实矩阵给出两侧符号与严格误差。对原指定两侧根，四个 Laurent 缺陷恒等式已在同一 Lean 4.35 环境中推出强制右下块全部九项单位模，得到中心邻域所需的完整物理 Gram。原球上还须证明两个统一界，分别控制法向雅可比与投影残差。[指定局部完成的全部单位模与 Gram](../../QatlibOpenQuestions/OpenQuestions/MUB6/PublishedFlat/Physical.lean)[真实切架](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrueTangentSize.lean) · [真实二阶项](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasTrueSourceQuadratic.lean) · [原行差的定向闭球图](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSignedEnclosure.lean)

Tao 筛的五级共 27,854 个不同数值模板已全部由内核检查，M=12 的 248,832 个原始编号已由十个具名模块验证，后三级 1,541,310 个拒绝格到模板的对应正在分批重放。全部 6,270 个末格与实际 155 个标签的对应已通过独立具名模块；从四级连续分类推出规范 Tao 无正交六元组的消费者也已通过。[末格与规范消费者](notes/tao-terminal-original-lookup.json) · [后三级具名重放](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18850)。[第二层实际输入](notes/tao-m12-named-kernels-18656.json) · [整球研究记录](routes/phase-atlas-cap-coverage.md) · [五级模板回执](notes/tao-template-kernel-18649.json)

目前 M=24 已按源顺序具名核验 [0,98304)，前 1,152 个物理模板和对应坐标均有回执。种子 0 阶段 C 已归并 [0,219)，对实际 23,871 个标号对同时给出物理结论，其中核准 21,842 个正交删边和 12,410 个无偏删边。[逐批完整原生回执](notes/tao-seed0-named-receipts.jsonl.gz) · [已完成的原序范围](notes/tao-seed0-kernel-progress.json)

| 证明义务 | 已有证据与剩余工作 |
| --- | --- |
| 每个 seed 的坐标框架可逆（`hMth`） | 在 Lean 4.35 内核中逐一检查了原始顺序的 **2,775/2,775 个** $4\times4$ 框架。每个二进制有理数精确转为整数除以二的幂，余子式展开证明行列式非零，再运输到实矩阵的 `IsUnit Mth.det`。这是每个 seed 的一个完整字段。[可直接重放的生成证明及哈希](formalization/README.md) |
| 切向列范数和 Frobenius 范数（`hcol`、`hfrob`） | 已按原阈值对所有 2,775 个种子的 19,425 个 Gram 矩阵完成独立整数检验。对任意实切向量的通用 Lean 证明以及第 0 至 11 个 seed 的全部 84 项具体核验均通过。[阈值、消元证明与数据生成](formalization/README.md) |
| 球面上的每个方向至少落在一个球冠中（`hcover`） | 2,775 个 seed 球与 1 个 Fourier 球共 117,391 个球冠，已将分割树存入工作区。独立程序以整数逐叶核对全部 2,776 个球面。截至远端 job 23231，已有 848 个发布球面的全方向覆盖通过具名 Lean 核验，区间为 `[0,151)` 和 `[513,1210)`。并入本地逐球回执后共有 854/2,776 个不同球面。具体球、通用凸性证明、反射式检查器的范围与运行方法见[球面覆盖记录](routes/phase-atlas-cap-coverage.md)。另一份较短的精确证书利用极点及其四条邻边，已经逐项复核全部 550,347 个极点，并把核验器与一个真实球的实数全称命题接通。[极点法与核内实例](routes/phase-atlas-polar-neighbors.md) |
| 命中球冠后确实进入目标图的内部（`htransfer`） | 13,519 个同角度转移（T0）全部通过有理数矩阵检验，其中 87 个有非零绕数。连续索引 1120 至 1134 的 44 条和第 0 个 seed 的第一个球冠均通过连续全称 Lean 证明，另有区间 $[1135,1145)$ 的 50 条在远端以独立 Lean 模块通过，累计 95 个不同的 T0，包含非零绕数。对第 0 球的第 8 个球冠和第 2346 球的第 0 个球冠，原 Arb 检验分别通过一次 T1 和一次 T3 转移。三个实际 Gram 证书和 T1 的两个方向裕量在 Lean 成立；非线性完成的全帽余项与图坐标仍须证明。[实际 T1 与 T3](notes/first-corner-transfers-20261201.md)[同角度转移与实际见证](notes/atlas-affine-transfers-20261201.md) |
| 第 0 个 seed 的阶段 C 末层 | 已原样重放四级筛选，并在 Lean 中为全部 741 个标签及 21,277 个实际保留格证明半径和连续位移界。整个归一相位域的网格覆盖、父格排除继承和 741 个标签上的双团排除也已通过。对实际标签 13 和 330 已由内核证明全相位球上不可能互无偏。原图进一步的联合删边还可用较大的二阶支撑图避开，四轮着色覆盖已重建。仍需把其余实际删格和删边接入连续语义。[精确范围与重放](notes/seed0-stagec-geometry.md) |
| 每个图上的四基排除 | `SeedBallCert` 要求对图上的连续参数给出相位包络、列范数与 Frobenius 范数界，以及阶段 C 证书。还需为真实数据构造相应证明，并处理 Fourier 图的逆映射、锚点和 Tao 的单独记录。原文件的 `records=[]` 和单列的 `tao` 对象必须按各自含义导入，空记录族无法见证 `C.tao`。[上游 seed 证书字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/Cert.lean) · [全域证书字段](https://github.com/JoeyT1994/NoFourMUBS/blob/827b48379bf52fc0272654afe54f682f7eb77036/lean/NoFourMUBs/SeedAtlas/EdgeXAtlas.lean) |

[`greatest_three_iff_no_atlas_quartet`](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasMaximum.lean) 在 OQ 的 Lean 4.35 锁下已通过：右侧是上游两个 `Fin 3` 区块上的任意四个酉矩阵及所有相对 Gram 元素条件，左侧是六维完整列基的确切最大数。证明双向保持矩阵坐标，复用公开库的三基构造，并把任意四组以上的家族限制到四组。同一严格消费者还核验了 [`greatest_complete_iff_no_atlas_quartet`](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompleteAtlasMaximum.lean)，它直接以 Mathlib 的复正交基为对象，给出同一个双向等价。两个方向与精确三基下界也已在独立工作区按正式模块名称构建，严格消费者使用 OQ 的 Lean 4.35 与固定 Qatlib。[远端命名模块回执](notes/complete-basis-named-modules-18637.json)

Tao 记录另有两项已核结果。对上游 cubic 指数表形成的整数 Gram 矩阵 $B=2J^\top J$，设 $P$ 为零行和、零列和子空间的正交投影。Lean 验证 $D=4B-36P$ 满足 $D^\top D=60D$，并由此证明对所有该子空间的实向量 $x$ 有 $x^\top Bx\ge9\|x\|^2$。这里的 $J$ 取十五对行 Gram 方程，条目与水平投影的整数恒等式由内核计算。接入上游 `Jac P ν` 的复指数和 Frobenius 范数定义还需要解析表示桥。另一路从上游 Arb 程序复原 155 个标签、70 条可能正交边并在 Lean 核实三着色：该图的团至多有 3 个顶点。沿这张 70 边图，须把每对正交向量送到指定边。另一条已核路线直接处理同一批连续标签的 2,607 边整数上界图，省去了逐条恢复 70 边的前提。两条路线都需要证成任意无偏向量的完整标签覆盖。[Gram 证书](../../QatlibOpenQuestions/OpenQuestions/MUB6/AtlasTaoGram.lean) · [Tao 图源、构造与核验](experiments/tao-clique/README.md)

对 Tao 筛的五级网格，所有中点都可写成 $2πk/576$。Lean 用 64 项有理 Taylor 多项式和 π 的双边界证明每个复指数的绝对误差至多 $10^{-18}$，并从任意连续相位到中点的距离推出第一种删盒规则。第一层在 7,776 个闭盒中排除 264 个不同的实际盒。对每个盒核对一列真实 Tao 指数，再证明每个实际无偏点必落入其余 7,512 盒之一；保留列表的顺序与原作者第一层的 SHA-256 一致。取整筛与 Arb 原程序的五份保留序列哈希逐层吻合。后四层各一个具体二阶拒绝格另已通过 Lean；6,270 个实际末格也已全部接到 155 个源标签的连续半径。155 个实际连续标签球中任意六个向量不能两两正交，由 24,025 个中心比较与一阶扰动界得到。全部 6,270 个末格也已送入同一批连续标签。剩下的 Tao 全域覆盖需要完整的删盒核验证书。[连续六向量排除](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoLabelledBasis.lean)[Tao 相位筛的解析证明](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoPhaseGrid.lean) · [第一层的完整连续覆盖](../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoCoarseLevel.lean)

对 seed 0 的实际水平、垂直两组边方程，Lean 已从源文件的四个种子相位、六个中心坐标和同一个半径 $2^{-100}$ 各自证明球内存在唯一零点。证明从有理角度计算三角函数的严格误差，在中心验证 12 个残差分量，在整个闭球内验证 72 个 Jacobian 分量，再用原近逆和闭球收缩定理得到零点。严格消费者逐项审计三条标准公理。原始 224 位 Arb 程序曾单独重放 seed 0 的整个 C1 检验。这个无假设的局部根定理解决了该种子的两侧中心求解；同一对闭球上，两个三阶完成块的行列式均非零；水平签名的虚部严格在 $(8.69,8.70)$，垂直签名的虚部严格在 $(-8.70,-8.69)$。另有按实际相位极值选取的 4 个 seed 通过相同核验，累计 5 个 seed、10 个有向侧根。现已恢复全部 5,550 组中心输入并逐一完成外部区间检验。对首中心的同一对真实根，全部 36 个完成矩阵元素及 21 个法向方向上的 Jacobian Gram 矩阵亦已核验。其左逆在原中心成立。在 seed 0，Lean 又证明实际 $M_θ$ 参数的非零子球 $‖w‖_2≤2^{-113}$ 中双侧有向根持续存在。第 0 个种子的原半径约 0.1 的整个椭球已有连续严格性定理 `full_source_ellipsoid`，256 个有理格上均有 $R>19$，完整 Hadamard 的相位偏差仍须证明。[整椭球严格性](routes/seed-zero-full-radius-strictness.md)[原始精确数据](notes/no-four-mubs-seed0-center-sides.json.gz) · [六条方程与 Fréchet 导数](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedSideContraction.lean) · [全闭球定向与行列式](../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasOrientedCentersRegression.lean) · [无假设唯一根的严格消费者](../../verification/QatlibOpenQuestionsTests/MUB6SeedAtlasExactCentersRegression.lean)

独立登记的三基分类、OpenAI 的五基上界和九维种子判据分别保留在[来源清单](sources/README.md)。将无前提的全域排除应用于同一完整基模型才可交付精确最大数。原 [PR #1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的提交历史已归入[当前研究 PR #1946](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)，后续验证在同一条 PR 接续。

## 2. 已解决部分及精确作用

### 无损题目转换（G1–G19）

`isFamily_applyCommonUnitary_iff`、公共相位接口和正振幅规范化保留完整 `IsFamily`。`fourBasesExist_iff_unbiasedTriple` 是任意四基与三酉矩阵 `U,V,W` 的等价：三个矩阵以及全部三个相对矩阵 `UᴴV,UᴴW,VᴴW` 的元素模方均为 `1/6`。所有反向基对与全部坐标均保留。

进一步以正数 `q=√(1/6)` 去归一化、去相位，得到三任意复矩阵 `H,K,L`：每个 `AᴴA=6I`，所有元素模方为 1，三个相对矩阵元素模方为 6，三首行及 H 首列为 1。相对重叠缩放因子是 `q⁴=1/36`，不是 `1/6`。

`Qatlib.MUB.fourBasesExist_iff_linear132` 给出真正双向、无额外族限制的转换：

```lean
FourBasesExist ↔
  ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
  ∃ Y Z : Matrix (Fin 5) (Fin 5) ℂ,
    ReducedHadamardSystem132 P Y Z
```

Gram 正交导出精确行列和，19 个被省略复坐标由有限仿射和重建；完整 Gram、单位模与交叉重叠约束仍在重建矩阵上检验。`16+25+25=66` 个复槽、132 个实槽是**环境坐标数，不是解空间维数**。`reduced132_component_bounds` 将每个可行解放入闭根盒 `[-1,1]^132`。

代码在 [ComplexHadamardLinear](../../QatlibOpenQuestions/OpenQuestions/MUB6/ComplexHadamardLinear.lean)，完整类型绑定在 [MUB6LinearRegression](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。因此原题确实转换成这个完整多项式可行性问题；**可行域为空尚未证明**。

### 局部叶规则与被排除的错误路线（G3、G6–G7、G11–G15、G19、G24）

精确有理矩形界、列 Hermitian 重叠及相对矩阵重叠规则均有闭边界可靠性。132 坐标的消去末列、H 的八个边界和第九角点单位圆约束可作局部叶规则；严格分离才排除，接触圆周不得排除。

`RationalBoxCover.check_sound` 通过树结构要求两个闭孩子全部接受，拒绝未决分支与非法切分。原命题消费者保留具体证书与 `check root c=true`，并没有制造一个全根接受证书。

`MUBCover.entry_only_root_never_accepts` 证明仅用逐元素模长的任何有限树都不能接受原根。那个幸存的松弛平坦矩阵已经另证非酉，**不是四基反例**。今后的全域证书必须利用真正耦合的 Gram/交叉约束，不能只增加这一条错误路线的切分深度。

### 精确下界与固定 T0 排除（G20–G23）

[2012 Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/Qatlib/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md) 保存明确 2×3 乘积构造以及：

- `Qatlib.MUBProduct.bases_isFamily` / `threeBasesExist`：原模型中的三基存在；已知下界，不是新上界。
- `Qatlib.Papers.McNultyWeigert2012.canonicalUnextendibilityRestricted`：对**任意复向量**，不可能同时无偏于这个固定 T0 的 18 个基向量。`Qatlib.MUBCanonicalCertificate.no_solution` 是实际有限代数反证，物理内积到标量条件的桥已经给出，没有未知证书前提。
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

631 的 [BasisModel](../../QatlibOpenQuestions/OpenQuestions/MUB6/BasisModel.lean) 使用实际 `OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))`。603 的六个正交归一 QState 列在六维数学上也是完整基，不能因为表示不同就说它的下界不完整。

组合新增 [BasisColumnsBridge](../../QatlibOpenQuestions/OpenQuestions/MUB6/BasisColumnsBridge.lean)，通过已有 `columnMatrix_mem_unitary` 与 `basisFromUnitary` 正向实现完整基，反向使用标准完整基坐标和 `basis_coordinate_overlap`；两个方向均保精确复内积，不只保模方。`mub_family_exists_iff_complete_bases n` 保任意族大小的存在性，`four_bases_exist_iff_complete_bases` 对应原四基终点。`three_complete_bases_exist` 直接消费已证 `MUBProduct.threeBasesExist`，不重复 H/K 构造或 Gram 算术。完整类型和实际构造消费者见 [严格回归](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。这些是模型/下界桥，不提供四基上界。

### seed / Stage A 已有链与实际条件

详细推导在 [OpenAI Stage A](routes/openai-stage-a.md)。631 成果包括原任意四完整ONB→真实去相位H→共享九相位seed、两个真实消失和式；任意U(2)闭参数/有限四索引、真实两阶弧度导数与 sharp Taylor；共享seed余项/方向抵消与条件支持；真实分块双Gram、PSD/trace→polar、中心/实际算子界、显式逆与kernel框架、真实comparison三块平方和及条件z。

G56 给精确消失seed的十框架/逆证书，逆范数≤`1/√2`，但不自动认证近似存储中心。G53 在真实中心证书、共享能量和 `q<6` 下实际生成 polar 与四索引，给

`z ≤ √((Rs(√6+A*)/min(mB,mC))²+(6π/N+p)²)`，其中 `A*=min(2,‖E0‖+Rs)`、`q=Rs²(1+(A*²+6)/mC²)`、`p=q/(√6+√(6−q))`。

G57 给实际comparison rowblock的 `L=max(√6,‖C0‖√(1+(‖E0‖/mB)²))`、D max界与 `‖D PK‖=√6`。G58 原实现增加了GC/C核等前提，须作为加强前提的修订合同而非原v1完成；其旧公共输出不保z。组合的 [联合消费者](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompletionComparisonJointConsumer.lean)一次保同一polar、四索引、U、D及cell/z/L/D/DPK，避免拼接独立存在性。完整类型与真实π/3实例见 [联合回归](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md)。

G59 从精确消失seed证书以 `Rs=0,N=4` 返回生成cell，误差仍为`3π/2`，非零误差、更非accepted cover。[消失seed联合推导桥](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompletionVanishingSeedJoint.lean)进一步把联合消费者的全部中心证书从G56构造路径**推导**出来（GB/GC规范Gram逆公式字面进入公共输出），并在 `mB=mC=√2` 下给出 `Rs<1⇒q<6` 的统一半径margin；真实正半径实例取 `Rs≤1/2`（π/3在该margin下不可行，精确seed比通用mC=2更紧）。近似中心认证不在此范围。真实20×13 Jacobian、完整seed覆盖、B细化与同源C可靠图、可靠算术及实际全域证书仍未消去。

### 按当前 GOALS schema 组织的完整工作 unit

[GOALS](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/GOALS.yaml)的 unit 仅使用 `abstract` / `tier` / `depends_on` / `write_scope` / `gs`（含各 G 的 `acceptance`）。下面是数学状态与恢复入口，不向GOALS添加运行status、路线百分比或第二套metadata。父unit保持原终点；精确复用FQN在合同，不把2017 ODE或2019 SQ整算法终点冒作辅助引理前置。新MUB工作unit是完整数学工序，不是每个helper一个unit；历史进度只留PR。

| 工作unit | 已有接口/数学作用 | 当前残余与验收终点 |
| --- | --- | --- |
| `S4-MUB6-MODELS` | 建立双向完整的基/列向量/酉矩阵表示；复用精确三基下界；实现真实四基联合去相位；提供 [`MUB6ExclusionCoverageBridge`](../../QatlibOpenQuestions/OpenQuestions/MUB6/MUB6ExclusionCoverageBridge.lean) 同输入桥（在完全相同的矩阵 $H$ 与候选态上，将 `dephasedFourBasisHadamard b`、Frobenius 中心球重叠扰动 `CenterPerturbedCandidate` 与 `MUB6Root`/`MUB6Global` 排除端点完整打通）。 | 必须保持原题关于任意四基的量词范围与文献来源边界；严禁将模型桥接定理或局部覆盖成果误当作主问题四基上界完成的证明。 |
| `S4-MUB6-SEED-COVER` | 建立同 $H$ 的 seed 提取机制、全 $\mathrm{U}(2)$ 闭 bins 离散化以及精确 seed 框架；经 `603:G35`（[`SignedSeedGridFreeFullMatrix`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedGridFreeFullMatrix.lean)、[`SignedSeedCenterFourier`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedCenterFourier.lean)）证明 signed seed 闭球上完整 6×6 矩阵 Frobenius 距离 $< 1/6$、循环相位范数 $< 1/36 < 3/100$、8 个复 Hadamard 中心的 Fourier 单一置换轨道，以及实际源归一化列向量落入半径 $1/36 < 3/100 < 1/10$ 的 Stage C 循环相位球 `MUB6Global.InBall`（`actual_source_columns_in_cycle_ball`），并置换归约为单一标准中心相位表 `SignedSeed.canonicalCyclePhase`（`actual_source_permuted_columns_in_canonical_cycle_ball`）。 | 仍需构造覆盖全部合法 seed 的有限闭覆盖，并妥善处理圆周接缝、重复区域、缝隙并列、流形退化以及非固定中心的一般近似中心认证问题。 |
| `S4-MUB6-STAGE-A` | 建立平坦方向代数、polar 比较、高阶 Taylor 余项估计、完备条件 $z$ 范数界以及同见证 $L$ 算子；经 [`StageAConcreteJacobian`](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageAConcreteJacobian.lean) 构造显式 $20\times 13$ 实 Stage-A Jacobian 矩阵 `stageAJacobian`，证明一般 4 模共享 seed 方程对偶抵消恒等式 `stageAJacobian_four_row_cancellation`、任意非消失 seed 中心 `(a, b, c)` 与比较中心 $D$ 下的 4 模 9 列对偶抵消定理 `generalFourModeStageAJacobian_vecMul_seed`、线性支持归约恒等式 `generalFourModeStageAJacobian_linearSupport_eq`、`Jtheta = 0` 下线性支持恒零定理 `generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero`、余项支持 $\ell_1$ 上界 `generalFourModeStageAJacobian_remainderSupport_le_l1`、常数缺陷归约恒等式 `generalFourModeStageAJacobian_constantDefect_eq`，以及一般中心 4 模单元排除归约定理 `general_four_mode_stage_a_cell_excluded_of_uncoupled`；确立一般单位 seed 中心的 4 行共享 seed 线性界 `general_stageASeedLinear_sq_le`（$\le (R_s^2 / 2)^2$）、一般中心 4 模一阶扰动二次能量界 `sum_normSq_generalFourModeJSeed_perturbation_le`（$\le 64(\sum_r w_r^2)(R_s^2 / 2)^2$）、加权 $(9/8, 9)$ 二次 Taylor 余项包络 `general_four_mode_zero_jtheta_remainder_le`、`general_four_mode_theta_zero_remainder_le`（$\le \frac{9}{8}z_2 + 9 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2$）、一阶扰动分解引理 `stageALinearPerturbation_eq_add_zero_Jtheta`、三项无平方根加权 $(9/8, 18, 18)$ Young 不等式 `normSq_sub_add_le_weighted_eight`、4 项复 Cauchy–Schwarz 不等式 `normSq_sum_fin4_le` 与盒半宽 $h$ 下角度方向能量界 `sum_normSq_theta_Jtheta_le`（$\le 4 h^2 \|J_\theta\|_F^2$）、任意非零 `(Jtheta, theta)` 下的完整加权二次余项包络 `general_four_mode_full_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 18 z_{\theta,2}$）与仅依赖 $h$ 及 $\|J_\theta\|_F^2$ 的盒式余项包络 `general_four_mode_box_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 72 h^2 J_{\mathrm{Frob},2}$）、消去抽象 `hRem` 的自包含一般中心 4 模排除定理 `general_four_mode_zero_jtheta_cell_excluded`、`general_four_mode_theta_zero_cell_excluded`、`general_four_mode_full_cell_excluded` 与 `general_four_mode_box_cell_excluded`，以及任意精确单位 seed 中心上的常数消失定理 `stageASeedConstant_zero_of_exact_center`、一般中心双 Gram 块共享 seed 恒等式 `shared_seed_equations_of_general_seed_blocks` 与从实际 $6\times 6$ 复 Hadamard 源直接排除 Stage-A 单元的定理 `general_four_mode_actual_source_zero_jtheta_cell_excluded`、`general_four_mode_actual_source_theta_zero_cell_excluded`、`general_four_mode_actual_source_full_cell_excluded` 与 `general_four_mode_actual_source_box_cell_excluded`；在全部 48/64 拒绝混合角切片（`SignedSeed.rejectMixing j = true`，$R_s = 1/32, h = \pi/256$）的正宽度单元上严格证明无耦合（$37/768 > 0$）、单模 `--` 耦合（$583/12288 > 0$）、双模同时耦合（$287/6144 > 0$）以及参数化 4 模与全 4 模具体实例（$\sum_r |w_r| \le 6$，含 `signedSeedFullFourModeRowWeights = ![3/2, 3/2, 3/2, 3/2]`，余量 $139/3072 > 0$，`signed_seed_four_mode_rejected_cell_stage_a_excluded`、`signed_seed_full_four_mode_rejected_cell_stage_a_excluded`）排除证书，将 `general_four_mode_actual_source_box_cell_excluded` 在 signed seed 精确单位中心 `(-1, SignedSeed.signs, SignedSeed.signs)` 上具体化（有理余项预算 $7857/524288 \le (1/8)^2$，`signedSeed_box_zero_jtheta_remainder_sq_le`、`signed_seed_actual_source_four_mode_box_cell_excluded`），并给出从实际 $6\times 6$ Hadamard 源导出存活单元的无耦合、单模耦合、双模耦合、参数化 4 模、全 4 模及一般盒式证书端到端消费定理 `actual_source_surviving_cells_via_four_mode_stage_a_jacobian`、`actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian`、`actual_source_surviving_cells_via_general_box_stage_a_jacobian` 与 `actual_source_surviving_cells_via_general_box_full_four_mode_stage_a_jacobian`。 | 仍需将显式 $20\times 13$ Jacobian 排除证书从 signed seed 拓展至一般非消失 seed 中心，并结合 Taylor 余项 $E_r$ 的自动生成机制以覆盖全部 Stage-A 单元。 |
| `S4-MUB6-REFINEMENT` | 保根收缩算法与闭分裂检查器可完整复用。 | 需面向完整文献来源记录，证明 coarse/mid/fine/fallback 各级网格均不发生漏解，并完成批次半径运输与所有未决流向的严格归宿证明。 |
| `S4-MUB6-STAGE-C` | 实现基于单一共享源/位移（ONE source/displacement）、十二标签、两两不交的 6-clique 与 36 条跨 U 边的条件消费者；通过同输入桥、置换等变单中心归约及解析兼容图 `ballPairOrthogonalGraph`、`ballPairUnbiasedGraph`（`ballPairOrthogonalGraph_sound`、`ballPairUnbiasedGraph_sound`）消去抽象保边前提 `hO`/`hU`，将 signed seed 闭球全部 8 个酉中心严格归约为单一标准中心 `SignedSeed.canonicalCenter` 的无保边前提排除消费者 `no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs`；完成全部 8 个酉中心 6 个列球在半径 $1/36$ 下的 $6\times 6$ 兼容图完整分类与 `not_twoSixPattern_fullCenterColumnPhase`；证明全部 8 个酉中心的候选态至中心球重叠传输定理 `fullCenter_perturbedCandidate_inBall_center_overlap_bound`、`fullCenter_column_ball_candidate_center_overlap_bound` 与四基闭球端到端双向列-候选球中心重叠约束 `four_basis_signed_seed_canonical_column_candidate_overlap_bound`；定义标准中心与全部 8 个酉中心的解析 $U$-兼容谓词 `canonicalColumnCandidateUCompatible`、`fullCenterColumnCandidateUCompatible` 以及 Frobenius 兼容谓词 `canonicalFrobeniusCandidateCompatible`、`fullCenterFrobeniusCandidateCompatible`（在 $r_H = 1/6$ 下严格强于半径 $1/36$ 的 $U$-兼容谓词，`frobenius_one_div_six_lt_column_ball_one_div_36`、`fullCenterFrobeniusCandidateCompatible_imp_uCompatible`），证明置换等变等价性 `fullCenterColumnCandidateUCompatible_permutePhase6_iff`、`fullCenterFrobeniusCandidateCompatible_permutePhase6_iff`、解析兼容图与 `TwoSixPattern` 在图同构及八中心剪枝子类型传输下的双向保边与等价性（`ballPairOrthogonalGraph_permutePhase6_iff`、`ballPairUnbiasedGraph_permutePhase6_iff`、`ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`、`twoSixPattern_map_of_imp`、`twoSixPattern_equiv_iff`、`twoSixPattern_fullCenterUCompatibleIndex_iff_canonical`、`twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical`）、列球自排除定理 `not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le`、`not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le`、`fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le`（$s_c \le 1/36$）、四基闭球端到端解析 $U$-兼容与列球不交定理 `four_basis_signed_seed_canonical_column_u_compatible`、`four_basis_signed_seed_fullCenter_column_u_compatible`，并建立自动收缩至标准中心与八中心 $U$-兼容子类型 `CanonicalUCompatibleIndex`、`FullCenterUCompatibleIndex` 与更紧的 Frobenius 兼容子类型 `CanonicalFrobeniusCompatibleIndex`、`FullCenterFrobeniusCompatibleIndex`（含单射嵌入 `canonicalFrobeniusCompatibleIndex_to_uCompatible_injective`、`fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective` 及八中心至标准中心的置换传输双向等价 `fullCenterUCompatibleIndex_equiv_canonical`、`fullCenterFrobeniusCompatibleIndex_equiv_canonical`）的剪枝排除消费者 `centerPerturbedCandidate_cover_pruned_uCompatible`、`centerPerturbedCandidate_cover_pruned_frobeniusCompatible`、`fullCenter_perturbedCandidate_cover_pruned_uCompatible`、`fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible`、`no_complete_four_bases_of_fullCenter_pruned_ball_graphs`、`no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs`、`no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs` 与 `no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs`。 | 仍需完成全体候选球的完备覆盖、同源边关系保持以及真实可执行图的算法排除；计算容量上限（cap）或单点运行失败不得记为排除成果。 |
| `S4-MUB6-GLOBAL-CERTIFICATE` | 建立记录/批次/回退（Record/batch/fallback）格式审核机制与条件性原题消费者。 | 须经由可靠算术检查器实际接受所有源空间分片与全部最终几何分块，从而闭合任意四基存在性上界；原样复跑还需固定环境程序与机器执行证据。 |
| `S4-MUB6-LOCAL` | 给出精确 $T_0$ 及其显式邻域、两个局部柱以及 Sun 48 域的连续几何刻画；通过 `no_complete_four_bases_of_frobenius_polynomial_cover` 连接 Frobenius 源球与 `MUB6Root`。 | 仍需将 Sun 指定矩阵 $H$ 的全部候选态严格归约至 48 域；2012 年未覆盖的 $T_1$ 系列、轨道分类与 constellation 结构继续保留；局部路线不作为全局证明的必需前置。 |
| `S4-MUB6-ALGEBRAIC132` | 建立无损 132 环境实坐标系统、完整 Gram 矩阵约束、交叉模方条件及耦合叶结构。 | 目标为建立完整的代数反证或获取实际的全域根接受证书；明确不将朴素的逐元素暴力穷举作为默认推进方案。 |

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

### 603:G35：无网格全矩阵 `< 1/6` 半径、`< 1/36` 循环相位桥与八中心复 Hadamard 置换轨道

[完整矩阵半径与相位桥路线](routes/grid-free-full-matrix-draft.md)已将此前归档的全矩阵待验草稿正式形式化为 Lean 公共定理（参见模块 [`SignedSeedGridFreeFullMatrix`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedGridFreeFullMatrix.lean) 与 [`SignedSeedCenterFourier`](../../QatlibOpenQuestions/OpenQuestions/MUB6/SignedSeedCenterFourier.lean)，对应回归测试见 [`MUB6SignedSeedFullMatrixRegression`](../../verification/QatlibOpenQuestionsTests/MUB6SignedSeedFullMatrixRegression.lean)）：
1. 在舍入后的酉符号顶点 `U = vertex b` 处直接应用三块正交平方分解，省去先应用三角不等式再平方所导致的误差放大，严格证明下块紧化误差界 `‖completionBlockD H - comparison (vertex b)‖_F² < 637569 / 26214400 < (161/1024)²`（`actual_source_grid_free_lower_block_sharp`）。
2. 证明完整 6×6 矩阵分块平方和恒等式 `completion_block_frobenius_sq`，并结合 seed 块位移界 `seed_block_displacement_sq_bound`（`≤ (1/32)²`），严格导出全矩阵 Frobenius 距离界 `‖H - fullCenter b‖_F² < 663169 / 26214400 < 1/36`，即 `‖H - fullCenter b‖_F < 1/6`（`actual_source_grid_free_full_matrix`）。
3. 利用圆弧弦长凹性不等式 `6|φ| ≤ ‖exp(2πiφ) - 1‖`（在区间 `|φ| ≤ 1/6` 上成立）以及主值相位提取函数 `principalCyclePhase`，严格证明存在逐项满足 `|φ i j| ≤ 1/6` 且 `H i j = fullCenter b i j * exp(2πi φ i j)` 的循环相位矩阵，其 `ℓ₂` 范数满足 `√(∑ i, ∑ j, (φ i j)²) < 1/36 < 3/100`（`actual_source_grid_free_full_matrix_with_cycles_phase`）。
4. 证明全部 8 个满足 `goodSigns b = true` 的矩阵 `fullCenter b` 均为严格的 6×6 复 Hadamard 矩阵（`fullCenter_is_complex_hadamard`），全部位于标准六次单位根 Fourier 中心矩阵 `canonicalCenter` 在交换行对 `(2,3)`、`(4,5)` 与列对 `(4,5)` 生成的单一置换轨道中（`fullCenter_eq_submatrix_canonical`、`fullCenter_fourier_orbit`），并通过列均值中心化证明任意实际源的 6 个归一化列向量直接落入半径 $1/36 < 3/100 < 1/10$ 的 Stage C 循环相位球 `MUB6Global.InBall (fun i => fullCenterCyclePhase b i j) (1 / 36)`（`normalizeHadamard_column_inBall`、`actual_source_columns_in_cycle_ball`）。

### 具体 20×13 Stage-A Jacobian 与正宽度单元排除证书（`S4-MUB6-STAGE-A`）

[`StageAConcreteJacobian`](../../QatlibOpenQuestions/OpenQuestions/MUB6/StageAConcreteJacobian.lean)（包含验算脚本 [`stage-a-concrete-jacobian-checks.py`](routes/stage-a-concrete-jacobian-checks.py) 与回归测试 [`MUB6StageAConcreteJacobianRegression`](../../verification/QatlibOpenQuestionsTests/MUB6StageAConcreteJacobianRegression.lean)）彻底消除了 `SharedJacobianSupport.lean` 中对抽象矩阵 `A : Matrix (Fin 20) (Fin 13) ℝ` 的占位依赖：
1. 显式构造了由 4 个共享 seed 实相位方程（行 `0..3`）与 16 个 comparison 模方一阶线性形式（行 `4..19`）在 9 个 seed 相位（列 `0..8`）与 4 个角度偏移（列 `9..12`）上展开的 20×13 矩阵 `stageAJacobian`；形式化证明了矩阵-向量乘法分解式 `stageAJacobian_mulVec_seed` 与 `stageAJacobian_mulVec_flat`、对偶转置向量乘法分解式 `stageAJacobian_vecMul_seed` 与 `stageAJacobian_vecMul_theta`，以及第 0 行单模耦合与一般 4 模线性组合耦合下 9 个 seed 列的精确代数抵消恒等式 `stageAJacobian_seed_row_cancellation` 与 `stageAJacobian_four_row_cancellation`。
2. 证明了统一的 20×13 方向不等式 `stage_a_jacobian_direction_bound`，并建立了正宽度单元排除核心判定定理 `not_stage_a_cell_of_jacobian_certificate`。
3. 在 signed seed 中心处实例化出具体矩阵 `signedSeedStageAJacobian`、单模耦合矩阵 `signedSeedCoupledStageAJacobian`、一般 4 模耦合矩阵 `signedSeedFourModeStageAJacobian`、双模同时耦合矩阵 `signedSeedTwoModeStageAJacobian` 与全 4 模具体耦合矩阵 `signedSeedFullFourModeStageAJacobian`（`signedSeedFullFourModeRowWeights = ![3/2, 3/2, 3/2, 3/2]`）。在一般非消失 seed 中心 `(a, b, c)` 与任意比较中心 $D$ 下，构造 4 模扰动 `generalFourModeJSeed` 与耦合矩阵 `generalFourModeStageAJacobian`（满足恒等式 `signedSeedFourModeStageAJacobian_eq_generalFourModeStageAJacobian`），证明 9 个 seed 列精确对偶抵消定理 `generalFourModeStageAJacobian_vecMul_seed`、线性支持归约恒等式 `generalFourModeStageAJacobian_linearSupport_eq`、`Jtheta = 0` 下线性支持恒零定理 `generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero`、余项支持 $\ell_1$ 上界 `generalFourModeStageAJacobian_remainderSupport_le_l1`、常数缺陷归约恒等式 `generalFourModeStageAJacobian_constantDefect_eq`，以及一般中心 4 模单元排除归约定理 `general_four_mode_stage_a_cell_excluded_of_uncoupled`；严格给出一般单位 seed 中心的 4 行共享 seed 线性界 `general_stageASeedLinear_sq_le`（$\le (R_s^2 / 2)^2$）、一般中心 4 模一阶扰动二次能量界 `sum_normSq_generalFourModeJSeed_perturbation_le`（$\le 64(\sum_r w_r^2)(R_s^2 / 2)^2$）、加权 $(9/8, 9)$ 二次 Taylor 余项包络 `general_four_mode_zero_jtheta_remainder_le`、`general_four_mode_theta_zero_remainder_le`（$\le \frac{9}{8}z_2 + 9 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2$）、一阶扰动分解引理 `stageALinearPerturbation_eq_add_zero_Jtheta`、三项无平方根加权 $(9/8, 18, 18)$ Young 不等式 `normSq_sub_add_le_weighted_eight`、4 项复 Cauchy–Schwarz 不等式 `normSq_sum_fin4_le` 与盒半宽 $h$ 下角度方向能量界 `sum_normSq_theta_Jtheta_le`（$\le 4 h^2 \|J_\theta\|_F^2$）、任意非零 `(Jtheta, theta)` 下的完整加权二次余项包络 `general_four_mode_full_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 18 z_{\theta,2}$）与仅依赖 $h$ 及 $\|J_\theta\|_F^2$ 的盒式余项包络 `general_four_mode_box_remainder_le`（$\le \frac{9}{8}z_2 + 18 \cdot 64(\sum_r w_r^2)(R_s^2/2)^2 + 72 h^2 J_{\mathrm{Frob},2}$）、消去抽象 `hRem` 的自包含一般中心 4 模排除定理 `general_four_mode_zero_jtheta_cell_excluded`、`general_four_mode_theta_zero_cell_excluded`、`general_four_mode_full_cell_excluded` 与 `general_four_mode_box_cell_excluded`，以及任意精确单位 seed 中心上的常数消失定理 `stageASeedConstant_zero_of_exact_center`、一般中心双 Gram 块共享 seed 恒等式 `shared_seed_equations_of_general_seed_blocks` 与从实际 $6\times 6$ 复 Hadamard 源直接排除 Stage-A 单元的定理 `general_four_mode_actual_source_zero_jtheta_cell_excluded`、`general_four_mode_actual_source_theta_zero_cell_excluded`、`general_four_mode_actual_source_full_cell_excluded` 与 `general_four_mode_actual_source_box_cell_excluded`。针对 signed seed 实例，严格证明在全部 48/64 拒绝混合角切片 `SignedSeed.rejectMixing j = true`（涵盖边界索引 `j = 0` 与 `j = 63`）、正宽度参数 $R_s = 1/32, h = \pi/256$ 以及余项界 $E_r \le 1/8, z \le 1/8$ 下，无耦合模式具备有理排除余量 $37 / 768 > 0$（`signed_seed_rejected_cell_stage_a_excluded`），单模对偶乘子 $x = ![-3/2, 0, 0, 0]$ 耦合具备有理排除余量 $583 / 12288 > 0$（`signed_seed_coupled_rejected_cell_stage_a_excluded`），双模同时耦合对偶乘子 $x = ![-3/2, 0, -3/2, 0]$ 具备有理排除余量 $287 / 6144 > 0$（`signed_seed_two_mode_rejected_cell_stage_a_excluded`），一般参数化 4 模对偶乘子 $x = -w$（$\sum_r |w_r| \le 6$，涵盖全 4 模 $w = ![3/2, 3/2, 3/2, 3/2]$）具备有理排除余量 $139 / 3072 > 0$（`signed_seed_four_mode_rejected_cell_stage_a_excluded`、`signed_seed_full_four_mode_rejected_cell_stage_a_excluded`）。进一步结合双 Gram 块恒等式 `shared_seed_equations_of_signed_seed_blocks`、全部 4 行共享 seed 线性界 `signedSeed_stageASeedLinear_sq_le`（$\le (1/2048)^2$）、一阶线性扰动二次界 `sum_normSq_stageALinearPerturbation_coupled_le`（$\le (3/1024)^2$）、`sum_normSq_stageALinearPerturbation_twoMode_le`（$\le (3/512)^2$）、`sum_normSq_stageALinearPerturbation_fourMode_le`（$\le 64(\sum_r w_r^2)(1/2048)^2$）以及紧化预算界 `signedSeed_budget_le_61_div_512`（$\le 61/512$）与 `signedSeed_budget_le_27_div_256`（$\le 27/256$），证明了直接消费无耦合、单模耦合、双模耦合、参数化 4 模及全 4 模具体实例 Jacobian 证书导出存活单元集合 $24 \le \mathrm{jt.val} \le 39$ 的端到端 Stage-A 消费定理 `actual_source_surviving_cells_via_stage_a_jacobian`、`actual_source_surviving_cells_via_coupled_stage_a_jacobian`、`actual_source_surviving_cells_via_two_mode_stage_a_jacobian`、`actual_source_surviving_cells_via_four_mode_stage_a_jacobian` 与 `actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian`。

### Exclusion / Coverage 同输入桥与全域重放核查（采纳 PR #53 评价建议）

针对全局评价 PR #53 对 `mub6` 提出的后续推进建议（“核 exclusion／coverage 的同输入桥并全域重放”），本轮新增实现 [`MUB6ExclusionCoverageBridge`](../../QatlibOpenQuestions/OpenQuestions/MUB6/MUB6ExclusionCoverageBridge.lean)、路由说明文档 [`exclusion-coverage-same-input-bridge.md`](routes/exclusion-coverage-same-input-bridge.md)、验算脚本 [`exclusion-coverage-bridge-checks.py`](routes/exclusion-coverage-bridge-checks.py) 以及回归测试 [`MUB6ExclusionCoverageBridgeRegression`](../../verification/QatlibOpenQuestionsTests/MUB6ExclusionCoverageBridgeRegression.lean)：
1. 针对任意给定的完整四基族 `b : Fin 4 → Basis6`（`BasisMUBFamily b`），确定性构造去相位矩阵 `dephasedFourBasisHadamard b`；在定理 `four_basis_dephased_same_input_bridge` 中严格证明：**完全相同的矩阵 `H`** 同时满足 631 覆盖链所需的双 Gram 矩阵、平坦性与首行首列规范归一化条件，以及 603 排除端点所需的量子态基族 `QState (Fin 6)` 与 12 个候选态的 `CommonCandidate H` 约束条件。
2. 证明同一候选态向量在 Frobenius 中心球 `‖H - H0‖_F ≤ r_H` 内的重叠扰动桥接定理 `unnormalized_overlap_perturbation_bridge`、`phaseSolution_center_residual_bound` 与 `commonCandidate_imp_centerPerturbedCandidate`；由此推导出直接排除完整四基的统一消费者定理 `no_complete_four_bases_of_frobenius_polynomial_cover`、`no_complete_four_bases_of_dephased_ball_graphs` 与 `no_complete_four_bases_of_center_ball_graphs`，并与 G34/G35 局部覆盖成果结合导出专用桥接定理 `signed_seed_eight_center_same_input_bridge` 与 `signed_seed_full_matrix_same_input_bridge`。
3. 进一步建立量子态与循环相位的置换等变变换 `permuteState` 与 `permutePhase6`（形式化证明保内积引理 `inner_permuteState`、无偏族保持引理 `isFamily_permuteState`、循环球保持引理 `inBall_permuteState`、扰动候选态置换引理 `centerPerturbedCandidate_submatrix_imp_permuteState` 以及单中心标准相位表归约引理 `inBall_fullCenterCyclePhase_imp_canonicalCyclePhase`），将 signed seed 闭球的全部 8 个酉中心 `fullCenter b` 严格归约为**单一**标准六次单位根 Fourier 中心 `SignedSeed.canonicalCenter` 与相位表 `SignedSeed.canonicalCyclePhase` 的 Stage C 排除消费者（`signed_seed_canonical_center_same_input_bridge`、`no_complete_four_bases_of_signed_seed_canonical_ball_graphs`、`actual_source_permuted_columns_in_canonical_cycle_ball`、`four_basis_signed_seed_canonical_cycle_ball_bridge`）。
4. 建立双中心 Stage C 循环相位球内积扰动包络定理 `inBall_pair_inner_norm_diff_le`（证明对任意 $\psi \in \mathrm{InBall}(v_a, s_a)$ 与 $\varphi \in \mathrm{InBall}(v_c, s_c)$，严格成立 $\bigl|\|\langle \psi, \varphi \rangle\| - \|\langle \mathrm{cycleVector}(v_a), \mathrm{cycleVector}(v_c) \rangle\|\bigr| \le \frac{2\pi}{\sqrt{6}}(s_a + s_c)$），由此定义解析中心球兼容图 `ballPairOrthogonalGraph` 与 `ballPairUnbiasedGraph`（证明保边可靠性定理 `ballPairOrthogonalGraph_sound`、`ballPairUnbiasedGraph_sound`），消去 `MUB6Global.no_four_of_ball_graphs` 中的抽象保边前提 $O$、$U$、$h_O$、$h_U$，导出无保边前提的排除消费者 `no_complete_four_bases_of_analytic_center_ball_graphs` 与 `no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs`。对标准中心与全部 8 个酉中心 `fullCenterColumnPhase b` 的 6 个列相位球在半径 $1/36$ 下给出完整 $6\times 6$ 兼容图分类：`ballPairOrthogonalGraph_canonicalColumnPhase_iff`、`ballPairOrthogonalGraph_fullCenterColumnPhase_iff`（非对角完全图 $K_6$，30 条有向正交边）、`not_ballPairUnbiasedGraph_fullCenterColumnPhase`（0 条互偏边）以及 `not_twoSixPattern_fullCenterColumnPhase`。证明全部 8 个酉中心的候选态至中心球重叠传输定理 `centerPerturbedCandidate_inBall_center_overlap_bound`、`canonical_column_ball_candidate_center_overlap_bound`、`fullCenter_perturbedCandidate_inBall_center_overlap_bound`、`fullCenter_column_ball_candidate_center_overlap_bound`，以及四基闭球端到端双向列-候选球中心重叠约束 `four_basis_signed_seed_canonical_column_candidate_overlap_bound`。同时，定义标准中心与全部 8 个酉中心的列对候选球解析 $U$-兼容谓词 `canonicalColumnCandidateUCompatible`、`fullCenterColumnCandidateUCompatible`，以及 Frobenius 兼容谓词 `canonicalFrobeniusCandidateCompatible`、`fullCenterFrobeniusCandidateCompatible`（在 $r_H = 1/6$ 下严格强于半径 $1/36$ 的 $U$-兼容谓词，`frobenius_one_div_six_lt_column_ball_one_div_36`、`fullCenterFrobeniusCandidateCompatible_imp_uCompatible`）；证明单调性引理 `canonicalColumnCandidateUCompatible_mono`、`fullCenterColumnCandidateUCompatible_mono`、置换等变等价性 `fullCenterColumnCandidateUCompatible_permutePhase6_iff`、`fullCenterFrobeniusCandidateCompatible_permutePhase6_iff`、解析兼容图在置换与八中心剪枝子类型传输下的双向保边性（`ballPairOrthogonalGraph_permutePhase6_iff`、`ballPairUnbiasedGraph_permutePhase6_iff`、`ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff`、`ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`、`ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff`）、列球自排除定理 `not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le`、`not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le`、`fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le`（$s_c \le 1/36$）、四基闭球端到端解析 $U$-兼容与列球不交定理 `four_basis_signed_seed_canonical_column_u_compatible`、`four_basis_signed_seed_fullCenter_column_u_compatible`，并建立自动收缩至标准中心与八中心 $U$-兼容子类型 `CanonicalUCompatibleIndex`、`FullCenterUCompatibleIndex` 与更紧的 Frobenius 兼容子类型 `CanonicalFrobeniusCompatibleIndex`、`FullCenterFrobeniusCompatibleIndex`（含单射嵌入 `canonicalFrobeniusCompatibleIndex_to_uCompatible_injective`、`fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective` 及八中心至标准中心的置换传输双向等价 `fullCenterUCompatibleIndex_equiv_canonical`、`fullCenterFrobeniusCompatibleIndex_equiv_canonical`）的剪枝排除消费者 `centerPerturbedCandidate_cover_pruned_uCompatible`、`centerPerturbedCandidate_cover_pruned_frobeniusCompatible`、`fullCenter_perturbedCandidate_cover_pruned_uCompatible`、`fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible`、`no_complete_four_bases_of_fullCenter_pruned_ball_graphs`、`no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs`、`no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs` 与 `no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs`。

## 6. 既有成果吸收与后续恢复边界

[吸收清单](absorption.md)严格按照完整基模型、无损代数归约、已知固定实例、条件性检查器、融合 seed 几何、G32–G35 局部覆盖、Stage-A 显式 20×13 Jacobian 排除证书以及同输入排除／覆盖桥进行系统分类与组织，绝不改动原始四基问题的量词范围。
所有已证明的通用数学源码均维持既有的归属约定；测试文件 `MUB6AbsorptionRegression`、`MUB6SignedSeedFullMatrixRegression`、`MUB6StageAConcreteJacobianRegression` 与 `MUB6ExclusionCoverageBridgeRegression` 严格绑定全部通用类型与非空实例消费者。
吸收准备状态、当前代码库的完整门禁校验、真实来源登记记录、独立审阅核验以及最终的合并入库均独立记账并分步推进；任何单项检查的缺失，均不得用于草率关闭原始全域排除目标，更不得冒充为已完成对来源论文的完整核验。
