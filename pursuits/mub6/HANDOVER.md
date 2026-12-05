# MUB(6)=3 研究交接

后续工作从 [NoFourMUBLean 的工作入口](../../README.md) 开始。下文的 OQ 分支名、原 PR 和本机工程路径保留用于溯源。迁移时的源码快照与续跑回执在 `archive/replay-20261205`。

## 给接手者的 prompt

> 在 OQ 的分支 `pursue/mub6-fourier-sc175-20261204` 继续研究，使用归档 PR #1946 的提交 `b065cb13d2` 核对原始快照。目标是在 Lean 中证明六维复空间中两两互无偏的完整正交基最多有三组。已有三基构造给出下界。先把 Group00 的四个原始种子 2346、2569、2598、2634 从有理数包络接到 SC175 局部排除，再扩至全部 97 个种子，核验全局覆盖定理能调用这些结果。首球和 Tao 从已有具名回执续跑。最终验收须读回完整最大元定理，确认所有证书前提已在库内证明，并审计其传递公理依赖。

[历史 PR #1946](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946) · [题卡](../../questions/mub6.md) · [完整证明记录](proof-plan.md)

2026 年 12 月 3 日 22:25（北京时间），PR #1946 关闭归档，未合并。远端保留的 `refs/pull/1946/head` 指向 `b065cb13d27e217358bc14fcf86af7a993485ca5`，原具名远端分支已删除。本地研究分支保留从该提交开始的完整历史。交接归档的 SHA-256 与下文一致，归档内清单列出的 256 份文件已逐一复验。[归档 PR](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1946)

## 12 月 5 日的升锁接续

Group01 的四条 `center_jets` 已把同一批实际矩阵的线性 Gram 界接到延拓公式，分别给出法向零阶缺陷和预测残差一阶界。Lean 在原侧根包络及实际投影矩阵上核验这些声明，四份回执逐一核对实际导入的 `center_gram_linear` 对象。二至四阶项仍需接合。[Group01 延拓系数回执](notes/fourier-group01-center-jets-kernel.json)

Group01 的原种子 2649、2656、2657 和 2662 已分别通过 `center_gram_linear` 的 Lean 内核检查与三公理审计。每条定理在同一个实际侧块补全矩阵上给出法向左逆缺陷 `1/2048` 和投影切向残差 `1/65536`。四个投影矩阵的范数上界分别为 11、15、13 和 13。回执固定独立重放工程的 Mathlib 锁，并逐项核对发布坐标、中心和切架的实际导入。整球二至四阶项及延拓仍在接合。[Group01 内核回执](notes/fourier-group01-center-linear-kernel.json)

本地分支已并入 OQ `main` 的 `87192762aa487ff51cfaaec3c1ce501bfadbec07`。Qatlib 锁为 `70cd56c9acc34b252bae8bc44fa8ed7329d655c2`，Lean 工具链、Mathlib 与 Physlib 锁保持同一版本。两份公开 Qatlib 快照的 Lean 源文件和 Lake 配置无差异。新锁下已回读并审计 `greatest_complete_iff_no_atlas_quartet`。该等价定理将完整互无偏正交基组数以 3 为最大元的陈述归结为排除四个矩阵基。[完整基等价定理回执](notes/complete-basis-equivalence-70cd56c9.json)

正在运行的首球、SC175 与 Tao 接合仍使用各自回执绑定的锁；下节的“当前锁”指当时的 `93adf0b6`。

首球的整球排除已通过 Lean 内核与标准三公理审计，包含 741 行的 274,170 个物理标签对，以及原首球的 144 片算术树。在冻结锁 `93adf0b6` 下，`MixedFirst.rows_zero` 已用同一个首球对象证明全局图谱在原索引 0 安装此证书。`greatest_from_first` 已从这个实际首球给出覆盖的初始点，并通过三公理审计。[首球全局接合回执](notes/seed0-original-index-global-consumer.json)

种子 2569、2634 的真实二阶投影 Gram 残差已在原中心包络内核准，上界均为 $(3/65536)\lVert p\rVert^2$。种子 2346 的 1 号原球冠已核验其正半径归一化方向满足同一个整数球冠不等式。种子 2569、2598、2634 的 52、17、35 个原始边界球冠均有 Lean 定理，在实际输出满足各自残差预算时将其送入目标单位球。[首球回执](notes/seed0-certified-first-ball-kernel.json) · [真实 Gram 回执](notes/fourier-physical-residual-graph.json) · [边界球冠回执](notes/fourier-group00-additional-boundary-gram-consumers.json)

四个原 Fourier 球的有理包络已通过 `four_exclude_of_roots` 接到真实 SC175 物理删边图与原发布半径。该定理已通过三公理审计，仍需提供全部 144 个根窗口的原始整数检查。同一 Lean 构建已证明 `atlas_at_pilot` 在 2346、2569、2598、2634 读取各自的局部排除，且已核验最大元消费者 `greatest_from_roots`。匹配相位、其余证书与边界覆盖仍是该消费者的前提。[四球局部排除回执](notes/fourier-group00-exclusions-from-root-checks.json)

97 个发布 Fourier 球的整球收缩、残差和相位误差预算已从原源码复算，并逐条用精确分数核查严格不等式。25 个 Lean 分组均已生成，逐组核验按原下标绑定半径与误差预算。最紧的自映射不等式在种子 2727，左侧与允许校正半径的比值至多 `9999744715/10000000000`。相位图与实际导数界仍需逐球接合。[精确复算回执](notes/fourier-97-wholeball-scalar-replay.json) · [97 条发布标量见证](notes/fourier-97-wholeball-scalar-witnesses.json.gz) · [Lean 源生成器](experiments/export_fourier_wholeball_scalar_rows.py)

97 个 Fourier 原样本已逐个用左投影的最小整数 Frobenius 上界复算整球标量。原半径与相位预算下，所有自映射余量均严格为正，最小值在 2744，超过 $8.78\times10^{-6}$。种子 2649 用上界 16 时自映射余量为负，按其原整数矩阵核验所得上界 11 时余量超过 $1.32\times10^{-4}$。97 个整数投影上界与各自的物理切向 Gram 残差上界相乘后均至多为 $1/65536$，正好是整球标量入口使用的一阶余项界。对应的真实中心矩阵与一阶射线系数已按原下标接合，Lean 复验由 Group01 起续跑。已逐字节核对 25 个 Lean 分组的复现输出，内核检查按 Group00、Group01 续跑。[精确复算回执](notes/fourier-97-direct-scalar-caps-preflight.json) · [93 个样本的高阶输入](notes/fourier-93-direct-jet-scalar-inputs.json) · [Lean 生成器](experiments/export_fourier_direct_scalar_caps.py)

首批四个投影算子上界已通过实际整数矩阵的 Lean 核验及三公理审计。种子 2669 的上界为 20、2688 的上界为 17、2689 的上界为 19、2690 的上界为 17。四个结论使用原发布近似左逆，已核对导入的通用范数定理和逐项整数分子。[内核回执](notes/fourier-first-four-integer-projection-caps-kernel.json)

Group01 至 Group04 的 16 个原 Fourier 球，其有理包络已在 Qatlib 锁 `70cd56c9` 下通过 Lean 内核。对每个原下标，内核核验了切架的 Gram 界和 π 的两个端点检查，并由四个具名 `centers` 定理给出真实投影中心的范数界。相同 16 个包络的切向拟合也已通过内核和三公理审计。核验包括 π 的两个端点、四个切向误差和原法向预算的总和界。全部 97 条原拟合的重生成摘要与发布记录一致。这些拟合到 SC175 局部排除的接合仍在构建。[新包络回执](notes/fourier-original-enclosures-01-04-kernel.json) · [16 个拟合回执](notes/fourier-tube-01-04-kernel.json)

同一批 97 个 Fourier 球的水平和垂直中心见证已从完整发布归档提取。逐项核对原角坐标、垂直坐标的转置顺序和定向，再逐字节重现全图谱清单中相应的 97 个 Lean 模块。97 个球的 194 份原侧箱也已通过半径减半后的精确有理不等式复算。最紧一项是种子 2728 的垂直侧，归一化收缩加位移界至多 `1/100000000`。共用定理 `PublishedGerms.checked_germ` 由原侧箱给出带定向的局部解析根，`PublishedGerms.join_germs` 在任意原仿射切架中拼出真实 Hadamard 矩阵。两者已在新锁下通过内核与三公理审计。Group04 的四份原输入正在复验。[共用定理回执](notes/fourier-published-germs-core-kernel.json) [半径减半回执](notes/fourier-97-half-radius-sides.json) · [复算程序](experiments/check_fourier_germ_half_radius.py)[中心见证](notes/phase-atlas-fourier-centers.jsonl.gz) · [Lean 源摘要](notes/phase-atlas-fourier-center-lean-inputs.json.gz) · [生成器](experiments/export_atlas_center_records.py)

97 个 Fourier 原样本的物理中心矩形和定量相位升维输入已用精确有理数逐项复算。以发布侧根的三角迹为输入，重算三个已知块与强制右下块，核对双侧定向、逆矩阵和残差，再用原图谱的水平相位生成短三角迹。四个 Group00 样本的实部、虚部和侧块逆矩阵网格逐项重现先前的 Lean 输入。全部 97 个样本的相位弦距检查均严格小于 `2⁻²⁴`。这份外部回执给出原输入和派生证书的散列。Group04 的 2681、2683、2685、2687 已分别通过具名内核检查和三公理审计。四个定理各包住真实拼接矩阵的 36 个复数条目。相位升维与真实解析侧根的接合仍在核验。[复算脚本](experiments/check_fourier_center_rectangles.py) · [97 个数值回执](notes/fourier-97-center-rectangle-and-gauge-preflight.json) · [Group04 四个具名矩形包络](notes/fourier-group04-center-rectangle-kernel.json)

同一原图谱的 97 个 Fourier 相位中心已全部通过冻结法向 Gram 的外部精确秩检查。逐个核对三角迹、实化 Jacobian 的整数网格和左预条件矩阵。最大行缺陷为 `7181429/402653184`，预条件矩阵的最大绝对行和为 `15321/4096`，分别严格满足 `1/3` 和 `5` 的原判据。Group04 四个种子的 `frozen_gram` 已通过 Lean 和三公理审计，在原相位盒内给出法向 Gram 正定、行列式非零和左逆等式。实际补全矩阵的相位升维仍需调用这四条定理。[Group04 内核回执](notes/fourier-group04-frozen-gram-kernel.json) [复算脚本](experiments/check_fourier_frozen_grams.py) · [97 个冻结 Gram 数值回执](notes/fourier-97-frozen-gram-preflight.json)

第二个普通种子（原图谱索引 1）的 144 个 Stage C 相位窗口已通过独立整数回放，共生成 300,102 个有序提示，其中 118,480 个是标签提示。原切架的分母为 $2^{65}$，切向线性判别中的系数在 64 位尺度下向上舍入为 1，换成 96 位尺度后为 429,496,731。原中心、切架、相位树和半径保持不变。所有窗口均使用原有的 783 个标签中心和向外取整到 $2^{-30}$ 的标签半径。窗口 $(0,0)$ 另用原标签半径验证了全部 203 个剩余箱。已提交 Lean 复验，包括具名窗口检查和切向参数的有理约束。物理删边图、整球 C1 及最终局部排除还需核验。[种子 1 回执](notes/seed1-stagec-preflight.json) · [相位窗口提示](notes/seed1-stagec-96bit-windows.json.gz) · [复现脚本](experiments/replay_seed1_tangent_precision.py)

原图谱索引 1 的发布图已有两轮五染色见证。第一轮从 783 个标签减至 51 个，第二轮剔除其余 51 个。两轮合用 356 个独立色集。复验生成器读取固定发布快照，沿用 SC175 的秩递增证明和有限行校验，已提交 Lean 构建。实际相位内积排除要由物理删边定理给出。[图证书生成器](experiments/export_seed1_stagec_coloring.py)

使用原来的 783 个标签中心和同一组向外取整的半径，物理删边在独立整数回放中取得 345,085 项直接判别及 44,239 项联合判别。把尚缺联合见证的 203 项关系保留为允许边后，两轮五染色仍足以排除两组相容的六团，现用 458 个独立色集。已生成 Lean 的逐行物理判别、两组六团排除和 Stage C 接合模块。整图的 Lean 构建仍待完成。[物理图与回放回执](notes/seed1-stagec-physical-graph-preflight.json) · [Lean 编译输入生成器](experiments/export_seed1_stagec_pairs.py)

原图谱索引 1 的整球严格收缩、残差和相位误差预算已由 `WholeBall.Seed1.source_passes` 在 Qatlib 锁 `70cd56c9` 下通过内核和三公理审计。该结论还要接到实际 Gram 雅可比、真实余项和匹配代表上，才能给出这个种子的 C1 证书。[原标量证明回执](notes/seed1-wholeball-scalars-kernel.json)

该普通种子的 `WholeBall.Seed1.enclosure` 已接到实际整球延拓定理。它在同一发布半径和同一相位误差预算下，核验了分别为 2⁻¹⁸ 和 2⁻¹⁰ 的中心及切架允许量。定理通过新锁下的内核与三公理审计，仍需供给实际物理导数和余项。[具名回执](notes/seed1-calibrated-enclosure-kernel.json)

原图谱索引 1 的单条发布见证逐字节重现了原有的 `Record0001.lean`。在 Qatlib 锁 `70cd56c9` 下，Lean 内核核准了水平正向与垂直负向的两侧唯一根。`SeedOnePhysicalCenter.physical` 直接读取这份根对象，证明在原角坐标处两侧补全为所有元素均为单位模、行列正交的复 Hadamard 矩阵，且通过三公理审计。`SeedOneGerm.physical_germ` 也已核准两侧根所在的解析分支可在原参数域的中心附近补全成物理 Hadamard 矩阵，同样通过三公理审计。相位提升和冻结法向 Gram 仍需接合。[解析中心分支回执](notes/seed1-original-physical-germ-kernel.json)[发布见证记录](notes/seed1-original-center-sides.json.gz) · [两侧根内核构建](notes/seed1-original-center-roots-kernel.json) · [物理中心回执](notes/seed1-original-physical-center-kernel.json) · [Lean 源生成器](experiments/export_atlas_center_records.py)

种子 2346 的 1 号发布球冠已通过全部 1,621 个三次分箱节点的具名 Lean 检查 `Cap2346CubicCap.checked`，实际导入的 15 个子树对象已逐一核对。Lean 还核准 `FirstOriginalCorner2346.target_inside`，它把满足发布残差预算的归一化坐标送入目标球 2711。这两个定理的传递公理都在白名单内。Lean 还从二阶预测残差、中心差和加权法向残差的三项界推出了发布目标球的严格内点条件。实际冻结投影下的法向三阶导数已核准为 $3386\tau^3$ 上界。结合三个低阶界，`correction_bound` 给出最后一项加权法向残差预算。把实际低阶导数和 `on_cap` 接到同一物理解仍待完成。[加权法向导数回执](notes/fourier-2346-cap1-weighted-jets-kernel.json)[严格内点回执](notes/fourier-2346-cap1-interior-kernel.json) · [分箱树回执](notes/fourier-2346-cap1-weighted-cubic-kernel.json) · [目标球回执](notes/fourier-2346-cap1-target-ball-kernel.json)

Tao 轨道排除已在新 Qatlib 锁 `70cd56c9` 通过独立 Lean 回读和三公理审计。该审计实际加载的 `TaoExclusion.olean` 与归档的已审计对象逐字节相同。[新锁 Tao 回执](notes/tao-orbit-exclusion-70cd56c9.json)

## 12 月 4 日的升锁接续

本节记录的工作基线是 OQ `main` 提交 `f39c18bbb4aa5101396121f337023e7a3cb9fe47`。

本分支最初以 OQ `main` 的 `9c5b2311e1c0e3d298327b9142b8aa32cac4692a` 为基线，采用 `53638b4b877035a9cd4eda36f909940ff3607149` 中的公开 Qatlib 锁。公开库的精确版本为 `93adf0b6c772cbd59b1197a7b3b9135548edb82f`，Lean 保持 4.35.0。新的研究分支从 `2948b40d3f7addd5e9afb1d80d65f4f82083664c` 接回已归档证据。历史回执的源码和对象摘要仍对应各自原来的构建。[公开库提交](https://github.com/quantum-atlas-ai/qatlib/commit/93adf0b6c772cbd59b1197a7b3b9135548edb82f)

新 Qatlib 锁下的定向构建已通过 `CompleteAtlasMaximum`、`FourierTube.Affine` 和 `MUB6PublishedFourierEdgeRegression`。其中 `Affine` 从缓存恢复。完整基等价定理和四个原始仿射包络已通过具名传递公理审计。`Affine` 的独立源码重验也已通过，所得 Lean 对象与缓存对象逐字节相同。完整基模型的等价定理仍以四组矩阵基排除为另一侧命题。[新锁构建与三个对象摘要](notes/qatlib-93adf0b6-directed-build.json)

SC175 已按发布坐标核准 125/144 个原整数检查，覆盖 917,918 个原提示词。独立工程中的窗口 (4,5) 已核准其 17,953 个原提示词，且与主工程的根源码逐字节一致。[原整数根](notes/sc175-cell04-05.json) 窗口 (7,0) 的 13,007 个原提示词已通过根检查与单公理审计。[原整数根](notes/sc175-cell07-00.json)  窗口 (1,0) 和新增窗口 (4,11) 各含 13,007 个原提示词，根定理均仅依赖 propext。当前合并工程可复用其中 122 个根对象，原几何工程中的 `(0,7)`、`(0,9)` 和 `(0,11)` 仍需核验同环境导入。106 个窗口已在原发布算子和半径下接到连续覆盖，对应 658,297 个原提示词。逐项回读确认这 106 个实际导入对象与当前合并工程中的对象 SHA-256 一致。[根对象索引](notes/sc175-audited-root-object-index-dec05.json) · [新增根窗口 (1,0)](notes/sc175-cell01-00.json) · [新增根窗口 (4,11)](notes/sc175-cell04-11.json) · [窗口 (9,8)](notes/sc175-cell09-08.json) · [新增窗口 (2,3)](notes/sc175-cell02-03.json) · [新增窗口 (3,8)](notes/sc175-cell03-08.json) · [新增窗口 (8,3)](notes/sc175-cell08-03.json) 首球相位树按原提示流去重为 144/144 片，37 片原几何构建与 144 片独立整数验证重合 37 片。Tao 的具名回执已接到第 55 批，M48 连续覆盖 `[0,535680)`，M96 连续覆盖 `[0,261120)`。[SC175 整数分片](notes/sc175-segmented-physical-cells.json) · [原工程的 17,543 词窗口](notes/sc175-cell00-09.json) · [窗口 (8,9) 的 11,722 词](notes/sc175-cell08-09.json) · [窗口 (9,2) 的 11,722 词](notes/sc175-cell09-02.json) · [窗口 (3,10) 的 18,506 词](notes/sc175-cell03-10.json) · [窗口 (1,4) 的 12,181 词](notes/sc175-cell01-04.json) · [窗口 (4,7) 的 12,181 词](notes/sc175-cell04-07.json) · [窗口 (2,1) 的 18,506 词](notes/sc175-cell02-01.json) · [窗口 (7,4) 的 12,181 词](notes/sc175-cell07-04.json) · [窗口 (10,7) 的 12,181 词](notes/sc175-cell10-07.json) · [窗口 (10,5) 的 17,953 词](notes/sc175-cell10-05.json) · [窗口 (5,8) 的 12,432 词](notes/sc175-cell05-08.json) · [窗口 (3,4) 的 12,726 词](notes/sc175-cell03-04.json) · [窗口 (8,7) 的 12,726 词](notes/sc175-cell08-07.json) · [窗口 (9,4) 的 12,726 词](notes/sc175-cell09-04.json) · [106 个连续窗口](notes/sc175-106-continuous-original-bars.json) · [首球原几何](notes/seed0-native-local-continuation.json) · [首球独立算术](notes/seed0-arithmetic-replay.json) · [Tao 分片](notes/tao-original-refinements/named-local-continuation.json)

SC175 原窗口 (8,3) 的连续排除已在原发布半径通过 Lean 内核。该定理导入该窗口含 12,849 个原提示词的整数根对象，公理闭包通过标准三公理审计。将新窗口与此前的 106 个坐标去重后，已有 107 个连续窗口通过核验。[具名定理、原根和实际导入对象](notes/sc175-cell08-03-continuous.json)

在当前锁下，`four_on_107` 已让四个原 Fourier 仿射包络在同一份 Lean 构建中逐一调用 107 个连续窗口。扩展消费者实际导入此前 106 个窗口的汇总和 (8,3) 的新对象，几何和四样本定理均通过三公理审计。定理仍以相位落入原仿射包络为条件。[四样本与 107 个原窗口的实际导入回执](notes/fourier-group00-sc175-107-window-kernel.json)

SC175 原窗口 (9,8) 的连续排除已通过 Lean 内核和标准三公理审计。该定理在原发布半径下实际导入含 12,849 个提示词的已核验整数根。四个 Group00 包络调用 108 个原窗口的 `four_on_108` 已在新锁 70cd56c9 下通过内核和三公理审计，累计覆盖 683,995 个提示词。定理仍需给定相位落入原仿射包络的证明。[窗口内核回执](notes/sc175-cell09-08-continuous.json) · [四个样本的实际导入回执](notes/fourier-group00-sc175-108-window-kernel.json)

SC175 原窗口 (4,11) 已在发布半径下通过 Lean 连续排除与三公理审计。该定理实际导入该窗口含 13,007 个提示词的原整数根。已核验的连续窗口增至 109 个，四个 Group00 包络调用第 109 个窗口的构建正在续跑。[窗口内核及实际导入回执](notes/sc175-cell04-11-continuous.json)

Tao 第 45 至 48 批已通过 Lean 内核，覆盖 M48 剩余的原序候选，接成全部 535,680 个候选的物理分类 `All48.physical`。这项分类的回执使用冻结的 Qatlib 锁 `4e8ad0ff0c86d3f869146d488f93ab1a3eec961f`，具名定理已通过标准三公理白名单审计。M96 已核准第 49 至 54 批，原序候选连续覆盖 `[0,245760)`。第 55 批的余下 15,360 个候选与整层物理分类 `All96.physical` 已通过 Lean 构建。该定理用全部 261,120 个原序候选和 5,631 个物理模板，实际导入的 28 个具名对象已逐项核对，源码内的公理审计通过。第 55 批的完整回执还核对了 M12 的最终物理模板及消费者 `Terminal`。其中 `terminal_flat_vector` 已通过 Lean 构建和模块内公理审计。最终轨道排除定理 `MUB6Joint.tao_excludes` 已在冻结锁通过内核与三公理审计，精确导入三个完整物理分类。分类源码可从冻结提交 `42ef564d19` 的生成归档恢复。全局覆盖定理 `greatest_with_tao` 已在冻结锁下直接调用 `tao_excludes`，并通过三公理审计。其实际导入的 Tao 轨道排除和三个物理分类对象都与冻结回执逐字节相同。该全局定理已消去 Tao 排除前提，仍需 SC175 邻域排除、四个原球的校正、其余种子及边球和两类边界覆盖。当前锁 `93adf0b6` 已重新构建同一全局定理并通过三公理审计。Lake 在新锁下实际导入的 Tao 排除及三个物理分类对象与冻结回执逐字节一致。[当前锁全局调用回执](notes/tao-current-lock-global-consumer.json) · [轨道排除及导入对象](notes/tao-orbit-exclusion-kernel.json) · [全局实际调用](notes/tao-frozen-global-consumer.json) · [完整 M96 物理分类与实际导入](notes/tao-original-refinements/m96-complete-physical.json) · [第 45 至 55 批与终止层回执](notes/tao-original-refinements/named-local-continuation.json) · [第 44 批两个候选段的核验对象](notes/tao-original-refinements/m48-batch44-candidate-ranges.json)

本轮归档了五个新窗口。原工程的 (0,5)、(0,7)、(0,10) 共 35,119 个提示词，独立算术工程的 (2,10)、(3,1) 共 12,118 个。五个具名定理均使用原始提示流，公理审计均只含 `propext`。[原工程 (0,5)](notes/sc175-cell00-05.json) · [原工程 (0,7)](notes/sc175-cell00-07.json) · [原工程 (0,10)](notes/sc175-cell00-10.json) · [独立算术 (2,10)](notes/sc175-cell02-10.json) · [独立算术 (3,1)](notes/sc175-cell03-01.json)

(8,10) 和 (9,1) 各有 6,059 个发布提示词，两个定理的完整类型均已核对。物理边的对称性定理 `OrderedPairs.directions` 已通过三条标准公理审计。它用升序标签对的物理检查推出两个方向的排除，覆盖同一标签的情形。原 408 标签图因此只需归约 83,436 对。全表汇总 `edges_checked` 已通过内核和三公理审计。[窗口 (8,10)](notes/sc175-cell08-10.json) · [窗口 (9,1)](notes/sc175-cell09-01.json) · [边对称性的源码与对象](notes/sc175-physical-edge-symmetry.json)

轻量算术工程已核准标签对 (0,297) 的两个联合乘子。Lean 同时证明两个发布位均为零、两个直接判据均为假，联合正交与互无偏判据均通过。三个具名定理只使用标准三公理。[联合判据的输入、导入和编译对象](notes/sc175-joint-pair00-297.json)

新归档的 SC175 窗口 (5,1) 已在内核验过 9,525 个原始提示词，并核准只依赖 `propext`。[具名物理定理及源码与对象摘要](notes/sc175-cell05-01.json)

窗口 (1,1) 已在原工程独立重验，原序 626 个提示词和五份实际源码均通过核对。窗口总数按发布坐标去重。[原工程具名回执](notes/sc175-cell01-01.json)

窗口 (9,10) 的 18,506 个和窗口 (10,1) 的 11,447 个发布提示词已分别通过 Lean 内核。两片均核对了原打包声明及实际导入的最后一个物理分段，传递公理只含 `propext`。[窗口 (9,10)](notes/sc175-cell09-10.json) · [窗口 (10,1)](notes/sc175-cell10-01.json)

窗口 (8,1) 的 18,506 个原发布提示词已通过独立算术项目的 Lean 内核。回执核对 51 份源码与实际导入，公理闭包为 `propext`。[具名回执](notes/sc175-cell08-01.json)

窗口 (3,2) 的 11,722 个原发布提示词已通过 Lean 内核。回执核对打包声明、原序词流和实际导入的分段对象，`sub2_3_2` 只依赖 `propext`。[具名回执](notes/sc175-cell03-02.json)

窗口 (2,9) 的 11,722 个原始提示词已通过 Lean 内核。回执核对了发布的打包声明、原序提示流和 32 份实际源码，定理 `sub2_2_9` 只依赖 `propext`。[具名回执](notes/sc175-cell02-09.json)

窗口 (7,10) 的 11,447 个发布提示词已通过整片内核验证，公理闭包只含 `propext`。回执核对了原打包词流以及实际导入的最后一个物理分段。[窗口 (7,10) 的原词流、源码与对象](notes/sc175-cell07-10.json)

窗口 (4,1) 的 11,447 个发布提示词已通过整片内核验证，公理闭包只含 `propext`。[窗口 (4,1) 的实际导入和源码绑定](notes/sc175-cell04-01.json)

窗口 (1,10) 已核验全部 11,447 个原始提示词，传递公理只含 `propext`。回执核对了原打包声明、整段提示流以及实际导入的分段证明。[窗口 (1,10) 的源码和编译对象](notes/sc175-cell01-10.json)

SC175 原版工程通过了窗口 (0,11) 的 13,289 个原始提示词。具名 `sub2_0_11` 合成按原序分段的物理检查，传递公理只含 `propext`。[原声明、编译对象与实际导入](notes/sc175-cell00-11.json)

新增的连续定理 `NextFive.at_bars` 在 SC175 原发布半径上覆盖 (1,9)、(4,2)、(7,9)、(10,2)、(11,5)。Lean 实际导入这五个窗口的具名物理证明，共 30,135 个原始提示词，并核验同一份 Fourier 中心算子界。定理只接受相位归一化和所在窗口条件。传递公理均在白名单内。[五个窗口、算子和实际导入对象](notes/sc175-next-five-continuous.json)

轻量工程的 `edges_checked` 核验了全部 83,436 个升序标签对。全表实际导入 17 个具名分块，源码归档与受测源码逐项一致，独立解包构建通过并恢复了逐字节相同的 Lean 对象。通用汇总引理 `ordered_of_rows` 已通过三公理审计，其数值定义对象也由连续相位树使用。物理根的接合引理 `continue_germ` 也已通过审计，仍接受极分解和球内一致估计作为前提。[全表与可复验源码](notes/sc175-ordered-edges-complete.json) · [物理根接合回执](notes/fourier-group00-side-bounds.json)

矩形包络的通用定理 `PilotBox.encloses` 已通过内核和传递公理审计。它用真实侧块的非零行列式核准右下块的逆矩阵表达，并在给定有理数检查和两侧根球条件下，为全部 36 个物理矩阵条目给出半宽 2⁻²⁶ 的实部和虚部包络。种子 2346 的具名定理 `PilotBox.Seed2346.physical` 已核验原水平、垂直侧根的全部 36 个复矩阵条目。通用定理 `PilotBox.Gauge.center` 已通过三公理审计。给定同一矩阵的矩形和三角函数有理检查，它构造原相位分支上的升维，水平 Frobenius 误差至多 2⁻¹⁸。种子 2346 的 `center_gauge` 已用原始两侧根盒和有理数据给出该误差界，并通过三公理审计。四个原种子的具名 `Actual` 定理分别对同一个真实相位矩阵核验冻结法向 Gram 正定、行列式非零及左逆，同时保留原根的局部物理分支。四个中心的 36 项复矩阵条目均已通过原有理矩形检查。四个中心均有原相位分支上的有界相位升维。整球仍待验证。[声明与实际导入对象](notes/fourier-group00-center-enclosures.json)

`from_source_gram` 已通过内核与三公理审计。它用同一个物理相位矩阵的 Gram 恒等式、四个角块字符和严格法向误差构造原参数图所需的 `MatchedChart`。回执采用冻结锁；四个原球仍需逐点给出该相位矩阵。[匹配代表的实际输入类型](formalization/joint/MUB6Joint/SideSigns/SourceBridge.lean)

种子 2346、2569、2598、2634 的原始有向侧根、实际相位和定量中心误差已接到原发布闭球的条件修正。定理仍须填入一致 Jacobian、残差、二阶项和切架差四项估计。[具名连续化回执](notes/fourier-group00-center-enclosures.json)

四个 Group00 切架的有理数回放已通过。先修正发布切架，使四个角坐标与原参数图完全相等，再取水平部分。修正量的 Frobenius 范数至多 2⁻³⁰。对整个复数中心包络，修正后切架的上三角 Gram 导数残差至多 2⁻²⁰。法向导数矩阵 `A` 的有理左近似逆 `B` 满足 `‖B‖_F ≤ 16` 与 `‖I−BA‖_F ≤ 1/2048`。这些数值界给出 2⁻¹⁵ 的条件切架误差，低于整球分配的 2⁻¹⁰。回放采用 Lean 的实部、虚部行序，使用 Python 标准库的精确分数。整球定理仍须接入 Lean 内核中的矩形导数界及相位坐标转换。[复验程序](experiments/check_fourier_group00_tangent.py) · [四组有理数回执](notes/fourier-group00-tangent-residuals.json)

种子 2346 的切架算术已通过 Lean。内核核验校正切架的原参数图读数、与发布切架的 2⁻³⁰ 差界、物理切向 Gram 残差的整数预算，以及对整个原中心复数包络成立的法向缺陷界 `‖I−BA‖ ≤ 1/2048`。内核也核验了实欧氏算子界。切架范数至多 1+10⁻⁸，左投影范数至多 16，原中心复数包络上的切向 Gram 残差算子范数至多 2⁻²⁰。[具名源码与公理回执](notes/fourier-group00-seed2346-physical-tangent.json)

种子 2569 原发布切架的校正误差、校正后的相位范数、左投影算子界以及整个有理中心包络上的切向 Gram 残差界已通过 Lean 4.35 内核及三公理审计。独立检查工程的 Mathlib 提交与当前分支一致，实际导入的 2569 算术对象已核对。[切架与导入回执](notes/fourier-physical-residual-graph.json)

2598 与 2634 的原发布切架已通过 Lean 内核及三公理审计。核对覆盖各自的校正误差、相位范数、左投影算子界与整个有理中心包络上的切向 Gram 残差。两个证明分别调用本种子的发布包络核验。 [具名声明及实际导入回执](notes/fourier-physical-residual-graph.json)

四个原种子的二阶校正已用精确有理数重放。校正沿用原闭球半径、相位误差预算、冻结法向基和直接行差坐标。有理包络控制一至四阶的投影残差、法向 Jacobian 和校正大小。沿原相位增量展开时，四个收缩自映射余量均为正，最小约 1.84×10⁻⁵。采用现有 Lean 五阶余项公式和法向导数的三阶射线估计时，四个余量仍为正，最小约 1.68×10⁻⁵。回执使用此前核验的物理中心包络和相位升维。Lean 已逐个核准四组标量预算，并验证半径和最终法向误差分配与发布记录相同。实际导数张量的整球估计仍在接合。[精确复验程序](experiments/check_fourier_group00_quadratic.py) · [四组系数及余量](notes/fourier-group00-quadratic-replay.json)

Group04 的 2681、2683、2685、2687 四个原样本已通过同样的整球二阶预测精确有理数复算。程序逐项对照原半径和法向预算，验证冻结法向 Jacobian 的候选左逆与谱上界，再用真实中心矩形核对导数系数。四个样本的射线收缩自映射余量均为正，最小约 1.44×10⁻⁵。实际导数张量和整球预测的 Lean 接合仍待完成。[复验程序](experiments/check_fourier_original_quadratics.py) · [四个原样本的系数与余量](notes/fourier-group04-quadratic-replay.json)

97 个发布 Fourier 样本全部通过物理中心矩形上的精确切架和法向左逆复算。切架校正、切向 Gram 残差和法向恒等缺陷分别满足原界 2⁻³⁰、2⁻²⁰ 和 1/2048。每个左逆候选均通过精确谱界验证。73 个上界至多为 16，其余 24 个采用逐样本上界，最大为种子 2728 的 91525/4096。这些回执提供后续 Lean 证明的输入。[复验程序](experiments/check_fourier_original_tangents.py) · [97 条原样本见证](notes/fourier-97-physical-tangent-inputs.json.gz)

Group04 的四个原样本 2681、2683、2685、2687 均已在 Lean 中核验切架校正、相位范数、左投影和真实中心矩形上的切向 Gram 残差。四份算术模块也核准了各自物理中心矩形上的法向缺陷界。实际导入的中心矩形对象与此前独立内核回执逐字节一致，传递公理通过白名单审计。[切架、法向缺陷和实际导入回执](notes/fourier-group04-physical-tangent-kernel.json)

同一批 Group04 原样本的 `Group04DirectRate.original2681` 等四条定理已通过 Lean 内核和三公理审计。直接法向估计采用已经核准的投影范数 16 和缺陷界 1/2048。各自的原半径与原误差预算下均通过收缩自映射与相位误差的标量检查。实际二至四阶 Gram 张量与这些标量仍需接合。[直接整球标量回执](notes/fourier-group04-direct-quadratic-scalar-kernel.json)

种子 2681 的 `center_gram_linear` 已把法向缺陷界及投影后的切向 Gram 残差界接到同一个发布中心矩阵。该矩阵由原水平、垂直侧球补全，其法向缺陷至多为 1/2048，投影切向残差至多为 1/65536。内核回执核对了实际导入的中心包络和切架对象，并通过三公理审计。[中心线性界回执](notes/fourier-group04-center-linear-kernel.json)

2346 首个球冠指向 2711 的原有序角已通过新锁下的定向检查。`native_signed` 在源仿射包络内证明确实重定相后的右侧签名虚部大于 1/20，下侧签名虚部小于 −1/20。该定理已通过三公理审计，目标参数严格内点与绕数等式仍需接合。[原有序角定向回执](notes/fourier-2346-cap1-native-corner-orientation-kernel.json)

`FourierEdgeReadout.deriv_inj` 已由 Lean 核验并通过标准三公理审计。如果可微相位图的局部坐标读出等于给定的单射线性参数映射，则其相位导数为单射。发布边图的实际坐标读出和该引理的接合正在构建。[内核回执](notes/fourier-edge-injective-derivative-kernel.json)

四个原种子的二阶相位框架算子界已通过 Lean 和三公理审计。原整球延拓现在可以直接接收用于核验实际 Gram 系数的同一个 Hadamard 族与相位提升，仍需整球 Jacobian 和投影残差估计。[二阶框架与实际相位延拓回执](notes/fourier-group00-quadratic-frame-kernel.json)

当前 Qatlib 锁已核准 `source_graph_in_tube`。在整球 Jacobian 和残差界成立时，真实匹配图在整个原闭球上的校正都留在原法向管内。`chart_predictor_error` 将这部分校正直接转成真实相位相对于二次预测式的误差界。两条声明通过三公理审计。[法向管与余项回执](notes/fourier-source-normal-tube-kernel.json)

`ProjectedFirst.action` 已把真实相位的一阶行乘积读回到投影 Gram 矩阵。种子 2569 的 `QuadraticPhysical2569.along` 已把原图二次相位项读回到实际冻结法向系数。`CenteredSecond2569.norm_le` 给出相应区间内的二阶算子界。三项均通过内核和标准三公理审计。[实际导入与源码回执](notes/fourier-physical-residual-graph.json)

种子 2346 的 `SecondBinding2346.bound` 已在实际复矩阵中心的整个有理包络上证明二阶投影 Gram 残差至多 `(3/65536) * ‖p‖²`。`PhysicalTensorGrid` 将三、四阶整数系数解释为同一相位图的真实行差乘积。`PredictorBudget` 已核准如何用逐阶算子界推出整球残差和法向射线界。上述声明通过标准三公理审计。[实际导入与源码回执](notes/fourier-physical-residual-graph.json)

`DirectNormalVariation.norm_le` 已通过内核和公理审计，使用同一个真实 Gram 方程控制从二次预测位置到法向管内任一点的 Jacobian 变化。`PhysicalTensorMap.projection` 也已核准由真实复数行乘积到投影整数张量的公式。将逐球区间常数代入这些定理仍在验证。[导数与张量回执](notes/fourier-group00-derivative-kernel.json)

2346 的第 1 号球冠转向 2711。按原球冠法向、半径和绕数重放精确有理数分箱后，二次预测器在目标归一化坐标中的范数至多为 `15/16`。当前加权法向余项和中心偏差的估计合计约为 `0.06098`，给目标半径余下约 `0.00152`。Lean 分箱重放、系数绑定、真实误差界和角点朝向仍需接合。[精确算术回执](notes/fourier-group00-first-nonlinear-box.json) · [重放脚本](experiments/check_fourier_first_nonlinear_box.py)

对同一个原始球冠，精确有理数分箱将物理二次预测与原发布仿射预测的差控制在目标归一化范数 `3/50` 内。按原 Gram 余项预算计入中心和法向校正的候选界，剩余余量为 `162604201951/125000000000000`。分箱按 Lean 使用的整数公式独立复算，内核重放和真实校正界仍待接合。[分箱数据与余量](notes/fourier-group00-first-cap-affine-residual.json)

2346 的第 1 个球冠通向 2711。已直接从待编译的 Lean 源码数值复算 8 个常数端点、16 个一次系数、40 个二次系数，并逐项核对原球冠的仿射预测和二次相位网格。实系数夹逼与物理预测差的 Lean 接合正在构建。 [源码数值与算术回执](notes/fourier-2346-cap1-lean-coefficient-inputs.json)

种子 2346 的第 1 个发布球冠沿用原加权三次项范数上界 13806。Lean 已核验 1,621 个分箱节点，并通过 `weighted_entries` 将目标读出加权后的 64 个有序张量列归入 20 个三次单项式，核验四行共 80 个系数区间。该定理读取 `ProjectedCubic2346` 的区间和 `Cap2346Output` 的实际加权读出，通过标准三公理审计。将结论用于同一张真实相位图的三阶余项仍在构建。[内核回执](notes/fourier-2346-cap1-weighted-cubic-kernel.json) · [复算程序](experiments/check_fourier_cap_weighted_cubic.py)

种子 2346 的原球冠 Cap001 使用目标 2711 的精确读出矩阵。导出的张量以列存储，每列含 21 个投影坐标。按此维度重算得到五个整方向加权 Frobenius 上界，依次为 `17172`、`16434`、`1180`、`2200`、`9890`。在原后验法向半径 `59/50000` 和解析输入成立时，修正后的有理数预算保留严格余量 `185089064451/125000000000000`。这份回执记录外部精确算术，五个张量与物理导数的 Lean 接合仍待完成。[维度检查脚本](experiments/check_cap2346_weighted_tensor_columns.py) · [输入散列与有理数回执](notes/fourier-2346-cap1-weighted-tensor-columns.json)

2346 的首个球冠可直接使用法向半径 $59/50000$ 的收缩图。按该法向半径重新计算 Jacobian 变动界，原参数半径和相位预算下的自映射余量为正，超过 $4.46\times10^{-6}$。旧法向半径对应的较大收缩率在这个小球上给出的余量为负。具名定理 `Cap2346SmallBudget.accepted` 已通过 Lean 内核和三公理审计，核准了相同发布参数半径和相位预算。保留该法向管结论的真实相位图接合仍在复验。[内核回执](notes/fourier-2346-cap1-small-normal-tube-kernel.json) [精确复算回执](notes/fourier-2346-cap1-small-normal-tube-preflight.json) · [复算程序](experiments/check_fourier_2346_small_normal_tube.py)

种子 2346 的 `PackedQuadratic2346.grid_eq` 已将预计算的 576 项整数网格与真实二次相位预测网格逐项接合，并通过内核和标准公理审计。三阶计算可复用这份已核验网格。[源码与实际导入回执](notes/fourier-physical-residual-graph.json)

种子 2346 的三阶 Gram 区间中点和宽度已按原算式核验全部 30 个物理通道及前 4 个左逆投影行，每行 64 项。共 34 条 Lean 定理均通过三公理审计，并实际导入同一份区间数据对象。余下 17 个投影行及整球残差接合继续构建。[具名行、源码与实际导入](notes/fourier-2346-cubic-physical-channel-kernel.json)

Group00 的通用导数界已通过 Lean 和三公理审计。五阶余项保留实际不为零的一、二阶缺陷，法向 Jacobian 沿同一二阶预测曲线使用三阶余项。带正半定补因子的有理矩阵谱界也已通过。逐种子的物理张量和整球收缩仍在接合。[通用估计的源码、导入与对象回执](notes/fourier-group00-derivative-kernel.json)

`PhysicalWeights.same_weights` 把直接 Gram 方程的冻结系数识别为同一个物理 Hadamard 中心的复数乘积。`Pilot.from_corrected` 将任一个通过整球校正的原始 Group00 种子送入全局图谱所需的匹配图字段。全局定理 `greatest_of_corrected` 已在原图谱下标调用该匹配图。三条定理均已通过内核和三公理审计，仍需提供四球校正、SC175 局部排除、其余球与边界证书及 Tao 排除。[物理权重、匹配图和全局调用回执](notes/fourier-group00-physical-bridge.json)

Lean 已核验四个整数检查用参数框架与原发布图一致，并把种子 2346 的切架误差转成其原闭球上的预算。实际直接 Gram 方程沿参数射线与二阶预测式相等，原点二至四阶残差的公式也已核准。实际张量的逐项包络与整球 Jacobian 界继续验证。[原图与 Gram 射线回执](notes/fourier-group00-physical-bridge.json)

首球的 `FirstTerminal.covered` 已通过内核和三公理审计。它从同一次构建实际导入的终止目录读取 21,277 个原保留格，并将每个格上的连续相位扰动接到原物理图的 741 个标签。`first_not_released` 已在当前锁下证明四个 Group00 原下标均与首球的下标 0 不同。整球入口 `CertifiedFirstSeed` 仍在接合。[终止格回执](notes/seed0-terminal-geometry-verified.json) · [首球下标核验](notes/seed0-distinct-from-fourier-group00.json)

首球物理图已在 `93adf0b6` 锁下核验完整 741 行，覆盖全部 274,170 个无序标签对。421 个实际编译对象的源码、原分支对应源码和公理回执已逐项核对，汇总模块 `AllRows` 已通过内核。同一次构建已核准消费完整相位树和物理图的 `CertifiedFirstSeed.excludes`，传递公理仅有三项白名单。该定理排除原首球内的四基扩张，单独公理读回及全局入口接合已经启动。[当前锁的逐行回执](notes/seed0-current-lock-physical-prefix.json.gz) · [首球整球排除及实际导入](notes/seed0-certified-first-ball-kernel.json)

当前锁下，`original_four` 已将 2346、2569、2598、2634 的每个发布仿射包络送入 SC175 的原允许扰动集。`four_on_recovered` 用同一个等价代表把四个原球分别接到 106 个已验原窗口，以原算子和半径分类连续相位。两个定理均已通过内核和三公理审计。四个原球的完整局部排除仍需要其余原窗口和完整 Stage C 实例。[四球、窗口与实际导入回执](notes/fourier-four-enclosures-recovered-windows.json)

`PhysicalRayDerivative.normal_action` 已将真实 Gram 映射的法向 Fréchet 导数识别为沿 2346 二次预测曲线使用的线性算子。`SecondBinding2346.bound` 核准真实投影矩阵的逐项区间归属，并从该区间推出二阶残差至多 $(3/65536)\lVert p\rVert^2$。相关定理均通过三公理审计。[法向导数回执](notes/fourier-seed2346-normal-derivative-and-second-box.json) · [真实二阶残差及实际导入](notes/fourier-physical-residual-graph.json)

`QuadraticPhysical2346.along`、`QuadraticPhysical2569.along` 和 `QuadraticPhysical2598.along` 已核准各原图的二次相位项与整数系数网格逐项一致。`CenteredSecond2598.norm_le` 已给出矩阵区间上的二阶界 $(1/32768)\lVert p\rVert^2$。2598 的真实投影矩阵区间归属仍待核验。[实际导入与审计回执](notes/fourier-physical-residual-graph.json)

`FirstOrderGram.action` 已把整数相位列对应的矩阵认定为真实一阶投影 Gram 导数。`PhysicalResidual.from_jets` 从同一物理映射的一至五阶射线导数界推出发布的参数闭球上的残差界。`NormalTaylor.increment` 核准沿法向坐标变动时的二阶余项界。三个声明均已通过 Lean 内核和三公理审计。[矩阵识别与整球残差回执](notes/fourier-physical-residual-graph.json)

从原相位基的整数列重新计算后，四个 Group00 种子的五组高阶矩阵区间均与原有理证书逐项一致。核对覆盖三阶和四阶残差、混合法向导数、法向二阶导数和二阶法向作用。真实 Gram 导数到这些矩阵的 Lean 等式仍在逐项接合。[有理复验程序](experiments/check_fourier_native_jet_boxes.py) · [输入与区间摘要](notes/fourier-group00-native-jet-boxes.json)

Lean 已核准把同一参数向量代入三阶和四阶矩阵时，按张量因子重排矩阵列保持结果不变。`CubicPredictor.action` 已将三阶真实预测残差写成原相位三阶与混合张量的算子作用，并通过三公理审计。[重排定理与公理回执](notes/fourier-physical-residual-graph.json)

`RayCoefficients.first_at_zero` 已通过内核及三公理审计。它把实际 Gram 映射的法向作用沿二阶预测曲线的一阶变化，精确写成物理中心的混合 Gram 张量。下一步对原种子 2346 的这个张量应用逐项有理数包络。[公式、导入对象和公理回执](notes/fourier-physical-residual-graph.json)

`PhysicalTaylorOrigin` 已在 Lean 中核准同一个去相位 Hadamard 中心的冻结系数、单位模界与零阶投影 Gram 残差。原闭球推导可以直接使用真实中心的矩阵 Gram 等式消去预测残差的常数项。[三个定理的源码与审计](notes/fourier-physical-residual-graph.json)

`ProjectedTensorBox.entry_mem` 和 `TensorEnclosures.checked_entry` 已核准带符号、重排后的各项张量求和仍服从逐项有理数包络。`DirectRateBudget` 已在四个原种子的发布半径和相位误差预算上通过修订后的标量收缩检查。真实法向变化界及各预测系数的逐种子绑定继续核验。[内核与公理回执](notes/fourier-physical-residual-graph.json)

对实际种子 2346，`CenterJets2346.jac_origin` 和 `CenterJets2346.residual_origin` 已用发布的有理数区间核验中心法向缺陷界 ‖v‖/2048 与预测残差一阶界 ‖p‖/65536。`TubeOperator.defect` 已核准如何将预测点上的界与法向位移界合成整管算子界。三项定理均通过内核与三公理审计。[源码和回执](notes/fourier-physical-residual-graph.json)

`MixedCoefficient.column` 将实际中心矩阵的混合 Gram 导数按四维切向与法向的有理列展开。`MixedChannelCheck2346.mid_eq` 与 `width_eq` 已逐项核准左逆投影前 30 个 Gram 通道的中点与外包络。2346 的混合导数、三阶与四阶残差的有理数矩阵区间均已有算子范数定理。其中 `ProjectedCubic2346.operator_bound` 已核准三阶区间上的谱范数上界 $12968429/32768$。真实导数与投影后区间的对应仍待核验。上述具名定理均通过三公理审计。[源码、实际导入与公理回执](notes/fourier-physical-residual-graph.json)

种子 2346 的 `ActualDirect2346.corrected` 已在冻结锁上通过 Lean 内核和三公理审计。该定理核准原发布图、闭球半径、实际 Hadamard 中心和二阶预测式，接受同一中心的整管法向 Jacobian 缺陷界和原闭球投影残差界。两项统一界及其在当前 Qatlib 锁上的整球复验仍待完成。[实测源码、导入对象和公理回执](notes/fourier-original-2346-continuation-interface.json)

`FrobeniusBudget` 的四个具名定理已通过 Lean 内核和三公理审计。四个原种子的原参数半径、法向管半径及相位误差预算都可采用更容易复验的 Frobenius 范数上界。实际 Gram 张量的区间归属和整球延拓仍在接合。[定理、输入上界和实际导入对象](notes/fourier-group00-frobenius-budgets.json)

## 12 月 4 日凌晨的本地验收点

截至北京时间 05:08，完整基的最大元定理仍有证书前提。四个原种子的整球四基排除及最终无前提上界尚待验收。

| 对象 | Lean 已通过 | 尚待核验 |
|---|---|---|
| 四个 Fourier 种子 | 四个原种子的整个仿射域已由 `Group00.original_tubes` 证明法向拟合误差不超过 1/50 弧度。每个输入相位矩阵已有同一等价代表，并已在四个原始 SC175 窗口完成实相位分类。[四个原始标号和受测定理](notes/fourier-normal-fits.json) | 对四颗整球排除四组基，再扩展到 97 球。 |
| SC175 | 已归档的整数检查覆盖 49/144 个相位窗口，共 128,631 个原提示词。33 个窗口已获连续覆盖，其中 4 个已消去半径和算子前提。原始 408 标签图上的六团排除已通过。[连续覆盖](notes/sc175-geometric-window-replay.json) · [四个原半径窗口](notes/sc175-four-continuous-slabs.json) · [原图](notes/sc175-released-graph.json) | 剩余相位窗口和物理边上的内积排除。 |
| 首球 | 原图的 741 行、274,170 对均已接入标签排除。两套树构建的具名回执去重共 93/144 片，分别有 37 片和 73 片，其中 17 片相同。[原物理图](notes/seed0-physical-graph.json) · [原几何构建](notes/seed0-native-local-continuation.json) · [独立整数构建](notes/seed0-arithmetic-replay.json) | 全部树分片进入同一个整球排除定理。 |
| Tao | M24 的全部 775,680 个原序候选和 9,611 个物理模板已接入 `All24.physical`。M48 已归档原序候选 [0,32,768)。[整层独立公理审计](notes/tao-original-refinements/m24-complete-physical.json) · [原序分片](notes/tao-original-refinements/named-local-continuation.json) | 继续 M48、M96 和终止层。 |

Tao 的整层 M24 物理分类已经通过。Lean 在独立审计模块中确认 775,680 个原序候选与 9,611 个物理模板的范围，并读回第 31 批同一个 `All24.physical` 对象。M48 已按原回执接续。[完整 M24 类型和三个公理审计](notes/tao-original-refinements/m24-complete-physical.json)

四个真实种子的仿射包络已接到原 SC175 相位窗口。`SourceTube.original_four` 为每个输入相位矩阵给出同一个等价代表，其扰动满足四项发布半径。`original_windows` 对该代表同时给出四个窗口上每条归一化射线的排除或原标签归属。两项定理都只要求源包络和相位域的定义条件。整球的四基排除仍需完整覆盖和物理图边。[四个种子与完整导入链](notes/fourier-normal-fits.json)

## 本轮已经复验的进展

原发布球冠检查已完成第 31 批，覆盖原序 `[1210,1589)` 的 379 个球面。各球面的 `sphereCovered` 均已在冻结 Qatlib 锁 `4e8ad0ff` 下通过内核和三公理审计。含此前 854 个历史球面与四个原 Fourier 球面，按球号去重共核准 1,237/2,776 个球面的全方向覆盖。第 32 批从 1589 继续。各球冠的邻球转移仍需接合。[续验回执](notes/phase-atlas-polar-local-continuation.json)

第 32 批又核验了原序 `[1589,1629)` 的 40 个球面。每个具名 `sphereCovered` 均通过内核和三公理审计，回读的源码和实际编译对象已逐球核对。按原序去重后累计 1,277/2,776 个球面。球面方向覆盖已得到这批证书，目标球转移另需相应的连续几何证明。[球面检查回执](notes/phase-atlas-polar-local-continuation.json)

在研究分支提交 `3571078c6b` 的源码上，Lean 已核验种子 2346、2569、2598、2634 的有理数包络检查和真实 π 下的投影中心范数界。`Group00.centers` 只取四行下标。四个见证的数值字段均与固定上游重新生成的字面值逐字相同。SC175 的几何接合和各球 C1 的证明进度仍需分别回读。[四个具体中心](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Group00.lean)

提交 `c57d9f64b1` 的联合定理 `group00_near` 已把上述四个种子的整个仿射包络送入 SC175 的半径 `7/40`。Lean 对每个包络内的真实相位阵构造等价代表及整数绕数，并核准三条标准公理。SC175 的 144 个发布子证书已按原证明声明拆为独立模块。其中 `Cell00_00` 已在 4.35 工具链编译成功。四球的无条件局部排除仍待其余有限证书和上游汇总定理构建。生成器可以从固定来源逐字节复现 Group00。97 个候选见证的全部字段和下标亦与交接快照一致。[几何定理](formalization/joint/MUB6Joint/Mixed/FourierGroup00Bounds.lean) · [有限证明拆分](sources/no-four-mubs/materialize.py) · [有理数见证导出](experiments/export_fourier_seed_enclosures.py)

在 `29d203062a`，Lean 从有理数 Gram 见证推出混合种子证书的列范数与 Frobenius 范数界。`checked_seed` 用原参数图、C1 和公共 Fourier 排除构造真正的 `Mixed.SeedBallCert`。在 `78b03b38cd`，`greatest_of_covers` 的结论已核对为完整复正交基族可达个数的最大元 3。调用时仍需提供 2,775 个种子证书、一个边球证书、两类边界覆盖及转移、Fourier 锚点、Tao 排除。两项构造的传递公理均在标准三公理白名单内。[混合种子](formalization/joint/MUB6Joint/Mixed/FourierChart.lean) · [全局消费者的完整声明](formalization/joint/MUB6Joint/Mixed/Greatest.lean)

联合定理 `greatest_from_seed` 已通过内核与三公理审计。给定种子及边球的边界覆盖与转移，覆盖类集是开闭集。一个半径非负的已构造种子给出其中的匹配类。严格种子空间的连通性和 Fourier 类附近匹配点的存在性推出 Fourier 类被覆盖。这个版本免去了单独证明 Fourier 矩阵属于专用边球的义务。实际种子、边球、两类边界转移和 Tao 排除仍需构造。[从真实种子推导 Fourier 锚点](formalization/joint/MUB6Joint/Mixed/SeedAnchor.lean)

首球物理删边已通过第 34 号批次，覆盖 741 行、274,170 个无序标签对。Lean 已在本机核准统一定理 `all_actual_pairs`。Tao 已通过原序第 44 号批次，最新的 48 等分层候选分片为 `[393216,425984)`。各具名目标的冻结源码和编译对象摘要已写入回执。[首球回执](notes/seed0-pair-rows-local-continuation.json) · [Tao 回执](notes/tao-original-refinements/named-local-continuation.json)

首球的 `MUB6Joint.Seed0Native.Slab00_08.checked` 已通过内核和三公理审计。原第 `(11,8,8)` 个密集格的 32 个子证明按五层 `Option.bind` 的实际中间后缀合成。此分片源码与编译对象的 SHA-256 分别为 `9c8c41e328ff335d353ee5681c5891c00b67b891d9a3a0f5f5d79aa0363b2825` 和 `6223799fafc5604f281942d4bb7efda4c6c631e6a7e1d6fddbf42ee48aba3174`。从冻结来源重新生成的 144 个分片仍包含原来的 326,422 个提示词，聚合 SHA-256 为 `4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203`。33 个密集分片采用子证明合成，其余 111 份源码与快照逐字相同。整树验收以 `Seed0Native.Whole` 和物理消费定理为准。[具名分片](formalization/joint/MUB6Joint/Seed0Native/Slab00_08.lean) · [子证明合成引理](formalization/joint/MUB6Joint/HintSteps.lean)

首球的 `Slab00_00.checked` 也已通过 Lean 4.35 内核及标准三公理审计。原格 `(9,2,9)` 从后缀 1369 到 2353，细分证明保持了这 984 个提示词。整片源码 SHA-256 为 `073a808e853615f929073e56dba960fc3678a1ae77293597cad1738a05f1e59e`，编译对象为 `46f9dba08e40c0c18202939ee955b33be072431ee6bf143e09c79b72c9a3192f`。[具名分片](formalization/joint/MUB6Joint/Seed0Native/Slab00_00.lean)

SC175 已直接核验 `Cell00_00`、`Cell00_01`、`Cell00_02`、`Cell00_08` 的物理检查。提交 `27e0228fec` 另已核验密集分片 `Cell00_03` 的 12,432 个原始提示词。分段解码等式只用 `propext`。同一分片的物理谓词 `sub2_0_3` 已在 Lean 4.35 的整数检查器通过，12 份子树证明合成原始整片检查，公理为 `propext`。四个 Fourier 球的局部排除还需要完整 SC175 半径定理。[密集分片回执](notes/sc175-cell00-03.json)[解码回执和复现命令](routes/fourier-seed-enclosures.md)

首球整树已有 37 个不同的具名分片通过源码、编译对象及公理闭包复核。Lake 独立回读了这 37 组输入输出摘要。`Slab10_05` 对应仓内保留的 994 词版本，后续整树构建已复用匹配的源码。[逐片回执和生成布局](notes/seed0-native-local-continuation.json)

四个发布种子 2346、2569、2598、2634 的原坐标、方阵行列式非零、朝向以及包络下标均已在 Lean 核对。`Pilot.rows_at_fourier` 证明向全图谱写入后能在这四个原位置逐项取回相应证书。`Pilot.greatest` 已通过内核与标准三公理审计，接受这份图谱并推出任意完整复正交基族的最大元 3。调用仍需共同的 SC175 排除、四个原球的匹配代表 C1、其余 2,771 个种子及边球、边界覆盖与转移、Tao 排除。[四个原参数图](formalization/joint/MUB6Joint/Mixed/ChartRows/Group00.lean) · [局部证书的全局调用](formalization/joint/MUB6Joint/Mixed/Group00Coverage.lean)

交接快照中的全部 35 个 Laurent 系数分片及汇总 `Table.real_modes` 已从冻结源码通过内核。对任意四个实弧度坐标，这个定理把原严格判别式等同于常数加成对 Laurent 模式的实部。审计公理为标准三项。每个真实参数椭球上的误差界和匹配代表仍需各自的证书。[判别式的精确展开](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasLaurentTable.lean)

SC175 的无前提六团排除 `ColorCertificate.no_two_six` 已通过 Lean 4.35 和公理白名单审计。它直接量化取值于 408 个原标签的两组各六个标签。六轮删除及 864 个独立色类足以排除所有交叉相容的正交六团。原图物理删边仍要证明，144 个相位树分片也须全部完成。[原图六团证书](routes/fourier-seed-enclosures.md)

对 1,042 个实际 Fourier 模式，`SourceFourier.weight` 给出绝对系数总量 5,038,848。`SourceFourier.strict` 已核验从逐模式误差、径向上界、中心和各阶矩证书推出指定种子整个参数椭球上的原判别式严格大于 1/2。取这四个种子仍须逐个提供数值输入并核验匹配相位。[已审计的整椭球消费者](../../QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSourceFourierBound.lean)

此前整片内核归约因内存限制失败的 SC175 `Cell00_04`，已在固定整数检查器上通过真正的 `sub2_0_4`。覆盖全部 5,107 个原提示词，仅依赖 `propext`。这里已经验到物理检查谓词。连续几何的 soundness 和完整 `Radius0175` 仍须在上游工程组合。[具名结果、摘要和复现命令](routes/fourier-seed-enclosures.md)

四个 Fourier 种子的 180 个原球冠已经通过 Lean 的球面方向覆盖检查。种子 2346、2569、2598、2634 分别有 58、55、22、45 个球冠，其 `sphereCovered` 对任意正半径成立。四个定理都只用标准三公理，全部源码符合冻结清单。联合定理 `PilotCaps.covers` 已在四个包络各自原有的半径上给出相应球冠。去重后的球面覆盖为 858/2,776。各球冠命中后转入邻球内部的证明仍需另外接合。[四球回执](notes/fourier-group00-boundary-spheres.json)

首球最后一批的 `physicalBatch034 : RowRange 730 11` 由第 730 至 740 行的 11 个具名定理合成。[最后 11 行与原批次的源及对象摘要](notes/seed0-final-pair-batch.json)

四个原球的标量收缩条件已通过 Lean 4.35。对种子 2346、2569、2598、2634，`checked2346` 等定理逐一证明发布的收缩、残差和误差不等式，并把检验使用的半径与法向预算等同于其 Fourier 包络的原字段。四项公理闭包都只含标准三公理。将这些数值应用于真实的 Jacobian、残差和匹配代表，仍属于整球 C1 的证明义务。[四球标量回执](notes/fourier-group00-wholeball-budgets.json)

四个原球的整球延拓已接上各自的法向基算子范数上界。Lean 核验了 `enclosure2346`、`enclosure2569`、`enclosure2598` 和 `enclosure2634`，从已验标量收缩条件推出各球的 `BoundedEnclosure` 接口，并对四项检查标准公理白名单。这个接口仍要求真实投影在整球上的 Jacobian 与残差界、中心物理解、二次项以及中心和切向误差。它们还须对这四个原始参数图分别构造。联合模块对象 SHA-256 为 `83e2b65aa4e45f554da2ed76c644d14b43ac7de430b4e39d0b931e5d5a893fbc`。[四个延拓定理](formalization/joint/MUB6Joint/Mixed/Group00FrameBound.lean)

四个 Fourier 种子的全部 19 个同角转移（T0）已核验原始参数图。种子 2346、2569、2598、2634 各有 1、3、5、10 项。四个 `all_valid` 定理证明源与目标朝向一致、两球半径为正、框架列按原绕数对齐，且单位方向落在指定球冠时进入目标内部。联合定理 `AffineCaps.interiors` 已将这 19 个原球冠的 `Hits` 条件接到每个源球的真实半径，得到严格的目标内点和精确绕数等式。[19 个源帽、目标球、绕数与 Lean 回执](notes/fourier-group00-same-corner.json)

四个 Fourier 种子的侧块定向检查中，种子 2346、2569、2598、2634 的右侧和下侧已经通过内核。每侧的 24 项有向正弦和在 4 个切向坐标和 9 个法向坐标的整个误差盒上严格大于 `1/20`。两个侧块使用相反的定向。逐种子的物理 Gram 解和 C1 匹配仍要接合。[原始角度导出、内核声明和公理闭包](notes/fourier-group00-side-bounds.json)

首球的全部 274,170 对物理检查及五色排除已经在同一定理中接合。对于落入这 741 个原标签的两组正交向量，`no_two_bases_in_actual_labels` 排除了交叉互无偏性。要把这一结论用于整颗首球，还需整树证明其中的全部候选向量进入这些标签。[原标签物理图回执](notes/seed0-physical-graph.json)

四个种子的球面覆盖已直接用于全局定理 `greatest_with_cap_transfers`。该定理仍需各球冠的转移、完整种子与边球证书，以及 Tao 排除。[回执](notes/fourier-group00-boundary-spheres.json)

在四个 Fourier 原种子的中心，八个 `oriented_root` 定理已通过 Lean 4.35。每一侧在本侧发布的闭球内有唯一满足原方程、行列式非零且定向正确的根。水平侧签名的虚部为正，垂直侧为负。中心结论与整球 C1 分别核验。[四个原始中心和八项公理审计](notes/fourier-group00-center-roots.json)

原版 SC175 连续定理 `PilotSlabs.covered` 已在 Lean 4.35 通过三公理审计。对第一、第二根坐标为 (0,0)、(0,1)、(0,2)、(0,8) 的四个相位子区，只要算子与半径满足原定理的界，区内每个实相位向量都满足发布的 Stage C 覆盖结论。四个原始物理判定及其导入对象已核对。这些坐标编号的是相位树子区。四个种子球的局部排除仍等完整半径定理。[连续定理](sources/no-four-mubs/sc175/PilotSlabs.lean) · [原始输入与输出](notes/sc175-four-continuous-slabs.json)

首球整数重放的独立工程已从同一套 326,422 个提示词重新生成。659 个 Lean 源文件与实际验证工程逐字相同，其中含 144 个根分片及整树组合源码。144 个具名分片已在这个工程通过内核，整树的 `integer_checks` 已在独立工程核准。共享 SC175 检查器的 975 个声明及原来源清单也复现一致。[生成器](experiments/export_seed0_arithmetic.py) · [源摘要和已验分片](notes/seed0-arithmetic-replay.json)

四个 Fourier 种子的原始中心闭球已经给出完整的六阶复 Hadamard 矩阵。Lean 核验了每个元素的模为一、左右 Gram 矩阵均为六倍单位阵，以及八个有向侧解在中心邻域的解析性。[十二个定理及输入回执](notes/fourier-group00-physical-solutions.json)

对四个原中心的任意仿射参数框架，Lean 已构造通过两侧原盒的连续六阶复 Hadamard 矩阵族。结论在零点的一个邻域内成立，整颗发布半径内的延拓仍待证明。[定理与审计](notes/fourier-group00-physical-solutions.json)

有理数相位、方向矩和五阶余项已接到真实 Fourier 判别式。定理 `FourierTableChecks.physical` 从同一行的各项精确算术检查，推出整个闭参数球上判别式严格大于 1/2。逐球算术继续按原坐标核验。[定理与前提](notes/fourier-rational-strictness.json)

四个原种子的精确标量余量均容纳中心误差 2⁻¹⁸ 和切向误差 1/1024，半径和最终法向预算分别保持原值。这项结论只涉及误差分配。[数据与内核回执](notes/fourier-group00-center-enclosures.json)

SC175 的统一定理 `Windows33.checked` 已按发布树的前两个根坐标组合 33 个具名物理分片，合计 56,678 个原始提示词，公理闭包为 `propext`。这 33 项给出相应坐标处的 `subL` 检查。另有单独通过的 `Cell07_07`，两者去重为 34/144 片、60,908 个提示词。四个 Fourier 包络的无条件排除仍需 SC175 全域证书。[33 片与实际导入对象](notes/sc175-windows33.json) · [独立 Lean 源码包](formalization/sc175-windows33.tar.gz)

原密集分片 (0,4) 的 5,107 个提示词已经接入连续几何。Lean 读取独立算术工程中同一个编译对象，在完整几何工程核验了 `Continuous.covered04`。几何定理通过三公理审计，从本地归档重建的几何源码与受测版本逐字相同。[重建入口](sources/no-four-mubs/materialize_sc175_windows.py) · [输入与审计](notes/sc175-geometric-window-replay.json)

SC175 原表的 `sigmaOK_` 在 Lean 4.35 的单次归约中停于 Taylor 网格。用固定源码逐项做精确有理数复算，36 个 Taylor 条目、算子误差标量和 36 行的行列对角占优不等式均成立。拆分器保留原表与阈值，为 36 个坐标生成独立 Lean 目标。完整奇异值定理以拆分后的内核回执为准。[有理数回执](notes/sc175-sigma-exact-margins.json) · [分片生成器](sources/no-four-mubs/split_sc175_sigma.py)

在当前 Qatlib 锁下，Lean 从四个原包络记录中读出 2346、2569、2598、2634，并证明这些下标各自唯一。直接 SC175 证书的全局消费者使用这一索引定理。[源码与实际导入回执](notes/fourier-group00-direct-atlas-indices.json)

四个 Group00 原球冠中的 154 个 T1 和 7 个 T3 已按固定原证书完成 224 位区间重放。从这些结果提取的 168 个有理 Gram 分解已逐项复算，其中每个 T3 分别核对参数界和相位距离界。真实相位的余项界和定向仍须接入 Lean。[重放与精确复算回执](notes/fourier-group00-corner-arithmetic.json)

Lean 已从原证书输入验证种子 2346、2569、2598、2634 的 57、52、17、35 个非同角球冠，覆盖 Group00 全部 161 个此类球冠，共 168 条具名的有理 Gram 界。每条界适用于任何满足对应有理预算的余项，公理审计仅列出 `propext`、`Classical.choice`、`Quot.sound`。[Lean 回执](notes/fourier-group00-corner-gram-kernel.json) · [分片生成器](experiments/export_group00_corner_bounds_lean.py)

2569 的 5 号球冠（目标 2695）与 2634 的 35 号球冠（目标 2678）沿用原左上角的行列重排。第二项同时取共轭转置。两项的角相位是原四个种子相位的精确线性变换。Lean 已在 π 的两个有理端点核准转移矩阵及正定分解，具名定理通过标准三公理审计。将两项用于真实矩阵角块仍需接合角块识别和侧支定向。[精确复算与内核回执](notes/fourier-group00-linear-t1-replay.json)

四个 Group00 原种子的混合项、三阶和四阶余项以及二阶雅可比项，均可先在 30 个物理 Gram 通道中计算，再施加同一个左逆。精确整数复算逐项核对了 124,320 个投影后的中点和外包络。2346 的分行 Lean 检查和四个原闭球的几何接合已送验。[复算回执](notes/fourier-group00-factored-interval-replay.json)

原 SC175 参数表的十组闭合有理数命题已通过 Lean 内核。回执涵盖标量界、发布半径非负、四层参数条件和四列不等式。每组公理闭包均为 `propext`、`Classical.choice` 和 `Quot.sound`。[源码](sources/no-four-mubs/sc175/LiteralParams.lean) · [内核回执](notes/sc175-literal-parameters-kernel.json)

Lean 已核准原几何对象上的 `AuditCover.parameter_check : T2ParOK cfg pq t2cfg tq2`。连续覆盖消费者 `AuditCover.covered_at_bars` 已在同一依赖闭包中通过内核和三公理审计，直接使用原发布算子与半径。该定理仍需要 144 个原根的检查结果。[覆盖消费者源码](formalization/sc175-next-five/geometry/SC175Consumer/CoverFromAuditedParams.lean) · [实际导入回执](notes/sc175-coverage-consumer-kernel.json)

33 个已核准的 SC175 算术分片已经共同用于连续相位覆盖。统一定理 `Windows33.covered` 在 33 个原始坐标上直接调用整组 `Windows33.checked`。几何定理通过三公理审计，从本地归档重建的几何源码与受测版本逐字相同。[重建入口](sources/no-four-mubs/materialize_sc175_windows.py) · [输入与审计](notes/sc175-geometric-window-replay.json)

四个原种子的仿射框架还可直接投影到 SC175 的 Fourier 切空间。精确有理数复算包含两个 π 端点、四个切向和原法向预算，所得四个整球法向误差上界分别小于 0.01255、0.01476、0.01318、0.01407 弧度。97 行的最大值小于 0.01587，均低于 1/50。这是直接从原数据得到的有理数检验，整球排除另需 Lean 几何与 SC175 证书。[四个拟合、全表摘要与重放口径](notes/fourier-normal-fits.json) · [精确重建](experiments/export_fourier_normal_fits.py)

SC175 六轮消除证明已经接上原几何工程的 408 个标签。`noTwoReleased` 对发布的正交和互无偏两张位表直接给出 `NoTwoCliques`；818 个行表声明与固定源码逐字相同。Lean 已核准 408 个原标签的全部 83,436 个升序对，含对角和正交及互无偏两种检查。`stage_from_ordered` 已通过三公理审计，从升序见证推出双向物理边界，并接受连续覆盖与着色排除来构造 `StageCCert`。原发布参数与完整连续覆盖的实例仍在接合。[图定理与内核回执](notes/sc175-released-graph.json) · [升序对与实际导入回执](notes/sc175-ordered-physical-pairs-and-stage.json)

四个原种子的八项侧块符号已由同一个 Lean 定理 `Pilot.signs` 组合，作用于各自的完整切向和法向误差盒。原几何中的 `original_signature` 将计算用的四相位表达式识别为真实三阶侧块的 `psi`。在给定 Hadamard、定相、原始角块和行列相位关系时，`matched_from_physical` 从两个严格符号推出匹配代表。[原始侧块、八个输入对象与公理审计](notes/fourier-group00-side-bounds.json)

Tao 的 M24 最后两个原序候选段 [761856,774144) 和 [774144,775680) 均已在本地内核通过。它们与第 30 批的终点相接。第 31 批还包含末段物理模板和整层 `All24.physical`，整批按各目标的回执验收。[末段两个内核对象](notes/tao-original-refinements/m24-final-two-original-ranges.json)

Lean 已在对应的 4 个原始 Fourier 种子上核验直接法向拟合：两个 π 端点、四个投影方向和包含发布法向误差的 1/50 总界。[原表对象与公理审计](notes/fourier-normal-fits.json)

原版 SC175 的四个连续相位分片已用源记录的四项半径和算子界封闭。定理 `covered_at_bars` 只要求输入相位在对应子区内并满足相位归一化。[几何回执](notes/sc175-four-continuous-slabs.json)

四个原 Fourier 种子 2346、2569、2598、2634 的冻结法向 Jacobian 已通过 Lean 4.35。`Group00.centers` 给出四个中心的 Gram 正定、行列式非零和规范左逆；`Group00.neighborhood` 将同样结论推广到每个相位分量扰动至多 $2^{-17}$ 的盒。内核构建与三公理审计已通过，四份种子源码可从归档输入逐字节重建。[源码和公理审计](notes/fourier-group00-physical-jacobians.json)

四个原 Fourier 包络已接入真实 SC175 相位分类。`group00_admissible` 从包络中的 Hadamard 构造一个等价代表和满足原发布界的扰动。`group00_windows` 用同一代表分类 (0,0)、(0,1)、(0,2)、(0,8) 中的归一化相位，给出物理排除或原图标签。两条定理通过三公理审计。剩余窗口和连续物理删边仍须接入四基排除。[实际导入对象与回执](notes/fourier-group00-stagec-physical-windows.json)

显式参数版 `stage_from_cover` 已在 Lean 4.35 通过内核和三公理审计。它用原发布半径、408 个标签及全部 83,436 对物理检查构造 Stage C 证书。实际导入的有序物理边、原图着色和标签尺寸对象与既有回执一致。同一构建环境中的 `parameter_check` 已提供精确切向参数，`covered_at_bars` 已证明由全部原根分片推出发布半径上的连续覆盖。接成无参数的 SC175 证书仍需全部 144 个原根分片。[源码与实际导入回执](notes/sc175-ordered-physical-pairs-and-stage.json)

真实 Gram 方程的三个整球接口已通过三公理审计。`QuadraticJacobian` 识别原二次预测曲线的法向矩阵及其一、二阶作用，`TubeJacobianRate.norm_le` 将射线导数界与法向差分界组合，`NormalRootSize.chart_size` 从真实投影残差控制校正根的大小。逐球的算子和余量仍须代入。2346 的 `center_gauge_tighter` 另将实际中心的水平相位误差上界收紧至 `1/480000`，供通向 2711 的原球冠转移调用。[声明与实际导入回执](notes/fourier-physical-residual-graph.json)

原边球 F6-012 的 31 条增广方程已在 `70cd56c9` 锁下通过精确的一阶和二阶系数检查。两个汇总定理和全部 62 条分行结论通过三公理审计，实际导入对象已逐项核对。真实 Gram 余项与整球连续覆盖仍待接合。 [具名定理和导入对象回执](notes/fourier-edge-augmented-jets-kernel.json)

原边球 F6-012 的 144 个相位框架系数与 16 个参数系数已从固定发布快照导入 Lean。内核核准参数矩阵非奇异、半径次序和框架平方范数界，三条声明均通过公理审计。独立有理数重放还检验了原点全部 31 个增广方程的一阶、二阶等式。原整球解析延拓及其边界转移仍待核验。[源码和回执](notes/fourier-edge-radius.json)

2346 第 1 个球冠的真实相位读出、冻结法向校正读出及原 Gram 投影后的加权映射均已通过独立工程的 Lean 内核和公理审计。同一球冠的右侧和下侧朝向也已在原仿射管上核准。目标球的物理余项与原轨道转移仍待接合。 [源码与编译对象回执](notes/fourier-2346-cap1-physical-readout-and-sides.json)

种子 2346 的 57 个非同角球冠已全部接到原有理 Gram 证书，覆盖 64 条具名结论。内核已核准实际球冠命中、原半径与归一化输入的绑定，逐球冠仍需代入物理余项界。三阶 Gram 系数拆分后，投影矩阵第 0 行的 64 列也已通过内核和公理审计，投影前的物理通道仍在重放。 [具名定理与对象回执](notes/fourier-2346-boundary-gram-consumers.json)

配套的 `CapGramInput.inside` 已通过 Lean 内核及三公理审计。它将真实球冠命中和相对于原仿射预测的严格余项界接到有理 Gram 证书，直接推出目标的开球条件。[源码与实际导入回执](notes/fourier-physical-residual-graph.json)

当前 Qatlib 锁已核准 `Cap.normalized_hit`。对任意正半径和有效球冠分母，真实物理球面上命中球冠的点经归一化后满足原有理 Gram 检查使用的单位方向、齐次末坐标和半空间不等式。传递公理闭包为标准三项。[声明和编译对象](notes/fourier-group00-boundary-spheres.json)

## 上一轮交接时的结果

| 范围 | 已核验的结论 | 待完成 |
| --- | --- | --- |
| Fourier 邻域 | 对 2,775 个发布的完整仿射误差包络，精确有理数计算及独立核验确定恰有 97 个完全落入重排后的 $7/40$ 邻域。2,646 个中心已在外，另有 32 个显式包络外点。 | 把 97 行数据在 Lean 中接到 SC175，逐球取得真实 C1，再接入允许复用该排除定理的混合证书。外点未必是 Hadamard 矩阵。[精确证书与复算](routes/fourier-seed-enclosures.md) |
| 全图谱判别式 | 所有 2,775 个最终有理数端点均在内核证明大于 $1/2$。实际整椭球的四阶 Fourier 算术经独立精确复算，最紧端点在种子 2728。 | 还要在 Lean 中把源 Laurent 系数、实际角度及方向矩逐条接到端点。混合证明中的 C1 匹配相位也有独立义务。[推导](routes/whole-atlas-discriminant.md) |
| 首球 | 已证 C1 和原着色的连续消费者。物理删边已验 23/35 批、592/741 行、174,936 个无序标签对。最近一次整树构建中有 10 个具名分片通过，源码及对象摘要在快照内；另外 `Slab10_05` 等较早结果见证明记录。 | 整树 144 个分片与全部 741 行尚未组合成无条件的首球排除。 |
| 球冠与 Tao | 已核 854/2,776 个球面的全方向覆盖。Tao 的 12 等分层已归并，24 等分层具名候选连续覆盖 `[0,294912)`，模板覆盖 `[0,3456)`。 | 球冠命中后进入目标邻球的转移另验。Tao 的 24、48、96 等分层还要完整接合。[覆盖](routes/phase-atlas-polar-neighbors.md) · [Tao 回执](notes/tao-original-refinements/named-local-continuation.json) |
| Fourier 中心法向 | 36 个整数实 Fourier 模的 Gram 分解和去掉四个切向后的实二次型下界已通过内核。 | 原版 `Jac F6phase`、`outNorm` 与矩阵下界的接合待核。[已验 Lean 定理](../../QatlibOpenQuestions/OpenQuestions/MUB6/FourierNormalDirections.lean) |

## 当前本地接续入口

SC175 轻量重放中的 408 个标签与固定发布源码逐字节一致。全表最大的半径分子为 54,144,546，分母为 1,073,741,824。核对所得整数余量为 532,296,364。Lean 已在图着色使用的同一个标签对象上核准标签数量，以及 Stage C 所需的每个标签的十倍半径严格小于 1。两条定理均无公理依赖。图着色与 Stage C 的整体验证仍在续跑。[原标签与内核回执](notes/sc175-released-graph.json)

SC175 当前先核验全部升序物理边和 144 个原始根窗口。在同一个 Lake 依赖闭包中，由 模块 `AllRootChecks` 的 `ReplayRoots.all_roots` 的原根检查经 `CoverReplay.all_at_bars` 提供连续覆盖，再由 `SC175Consumer.StageUpper` 合成原发布半径的 Stage C 排除。四球定理是 `MUB6Joint.MixedFourier.SourceTube.four_exclude`。这项验收通过后，`Direct97` 和 `DirectCoverage` 分别接入 97 个原包络和完整基的全局消费者。原工程的 `NoFourMUBs.X.Radius0175` 保留为备选。全局回执须保留尚待实例化的参数，最终对无证书前提的完整正交基最大元定理执行传递公理审计。

首球的真实三阶系数和二阶建议值的残差范数已在当前 Qatlib 锁下重新通过内核和传递公理审计。[新锁下的源码和对象绑定](notes/first-physical-enclosure-named.json)

首球标签图可直接构建 `QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SourceLabelObstruction`。相位树从[具名分片回执](notes/seed0-native-local-continuation.json)继续，终点是 `MUB6Joint.CertifiedFirstSeed`。Tao 按[原序回执](notes/tao-original-refinements/named-local-continuation.json)中最后一个完整批次续验。现有作业使用本机共享池。

## 12 月 3 日封存源码快照时的恢复顺序

1. **核对现场。** 读当前子仓 `AGENTS.md`，核对 #1946 的远端 head、本地工作树和构建资源。上游 NoFourMUBS 固定提交为 `827b48379bf52fc0272654afe54f682f7eb77036`。封存快照时曾停止相关本地构建及轮询，并撤回远端排队的 18867 第 2 次和 18893 第 3 次运行。已成功的历史作业与本机编译缓存均已保留。
2. **解包候选源码。** [源码快照](formalization/20261203-handover.tar.gz) 的 SHA-256 为 `ab2b6de065615aefd2813f910bcab3a18072b763094fddcfb7c30ca56fbf2ab6`。将其解到新的仓外工作目录，按 `MANIFEST.json` 的逐文件 SHA-256 核对。包中的 `oq/` 对应独立 QA 工作树的根，`joint/` 对应联合 Lake 项目根，`generators/` 包含生成器。按[联合工程说明](formalization/joint/README.md)创建两侧环境，再放入候选源码。新建联合环境时，先用 `oq/` 中的新版 `materialize.py`，执行 `python3 -B pursuits/mub6/sources/no-four-mubs/materialize.py --joint .lake/mub6-upstream`。这项配置让当前 OQ 仓提供共享模块，解决旧配置下 `BasisModel`、`TaoOrthogonalityGraphData` 双重定义的问题。候选源码保存在快照中，常规库构建不会把它们当作已验证结果。
3. **先验一组真实 Fourier 数据。** 在 QA 用仓规规定的 `qatlib-env` 调度定向 Lake 构建。先构建 `QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00`，排除 `FourierSeedReuse.center_bound` 和具名数据的首个错误，再构建同命名空间的 `Whole`。联合工程依次核 `MUB6Joint.FourierEnclosureGeometry`、`MUB6Joint.Mixed.FourierChecked` 和 `MUB6Joint.Mixed.Fourier97`。单独核 `MUB6Joint.Mixed.Greatest` 是否真的把两种局部证明接回任意完整基。上述目标在交接时仍是候选。混合消费者即使编译成功，也仍需填满全部种子、边界、转移和 Tao 字段。
4. **首球从失败点恢复。** `Slab00_08` 的失败句是 `run_root_11_8 T5_8 suffix1996 = some suffix4622`。该五维格一次消费 2,626 个提示词。修订后的导出器按原 `stepH/kidsH` 的顺序切到下一层的 32 个子格。144 片的 326,422 个词已逐字节复验，聚合摘要仍为 `4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203`；33 片的 Lean 证明布局发生变化。先核 `MUB6Joint.Seed0Native.RecursiveBin`，再核 `MUB6Joint.Seed0Native.Slab00_08` 和 `MUB6Joint.Seed0Native.Whole`。包中 `prior-checked/` 保存先前通过但布局有变化的两个分片；`receipts/seed0-slab-proofs.json` 可核对具体版本。物理行从第 23 号批次续验，最终核 `Seed0PairRows.AllRows` 和 `MUB6Joint.CertifiedFirstSeed`。
5. **其余分支按依赖接续。** Laurent 有序合并引理已通过。1.3 MB 单文件系数表在解释器内存上限处退出，快照中的 `SeedAtlasLaurentStages.Part00` 至 `Part34` 已按单独模块生成，尚待核验。先验 `QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentTable`，再验 `SeedAtlasSourceFourierBound`、联合工程的 `FourierPilot.Seed2728Physical`。Tao 原序从第 12 号批次续，源归档提交为 `42ef564d192b4b564f0f3aa0f49a6eee445e032d`。恢复球面作业前回读 18867 的历史，下一缺口为第 24 批 `[1210,1260)`。本机暖工作树仍可复用，先确认没有其他作业占用，再启动需要的单个目标。
