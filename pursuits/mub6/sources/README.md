# 固定原件与来源边界

六维四基排除的 [NoFourMUBS 固定 Lean 源、证书与两个消费者](no-four-mubs/README.md) 同时保留证书参数化的全域定理和半径 $7/40$ 的局部内核证书。


本目录保存数学研究所需的原件，而不是本仓逐轮运行日志或第二套 metadata。归档仅是便于离线核读的源快照；不得自动运行其中脚本，也不能以文件存在认证原论文本身。论文统一身份、正式结果标签与 coverage 仍归对应 metadata。明确来源绑定的源码归属为 [2012 Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/Qatlib/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)、[Sun Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/Qatlib/Papers/MutuallyUnbiasedBasesCommonStatesCompletionAndExtensionObstructions2026/README.md) 与 [OpenAI Paper](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/Qatlib/Papers/TheMaximumNumberOfMutuallyUnbiasedBasesInDimensionSix2026/README.md)；三者真实QuantumAtlas绑定仍有准入缺口，不移走源结果逃避检查。

| 原件 | 固定来源与保存范围 | 核验边界 |
| --- | --- | --- |
| [历史复现材料：OpenAI 小源快照](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/sources/openai-fd4-source.tar.gz) | `openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`，从既有53文件原件集合封装；两篇 PDF/TeX、原 Fourier Python、公开范围/入口及 pins/许可证 | 不是全仓 checkout，不含3395个大型 OAI 证明模块、上游工具链或 Mathlib；不含此前未取得的全局 C++/原 runner/运行档案 |
| [历史复现材料：Sun 官方源包](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/sources/sun-2610.12180v1-source.tar.gz) | [arXiv:2610.12180v1 原包](https://arxiv.org/src/2610.12180v1)，原字节保留，33个普通文件 | 包含原论文、C13/A119/nonsetwise 科学输入/源码/作者证据；本包使用 §9.3/Appendix D，不因此声称审完/认证全部论文 |
| [McNulty–Weigert PDF](mcnulty-weigert-1203.6887v2.pdf) | [arXiv:1203.6887v2](https://arxiv.org/abs/1203.6887v2)，2012-10-01 | T0、Eqs.(1)–(4)及 Theorem 1 固定实例的来源；其余 T1/分类/constellation 完整终点未由受限答卷覆盖 |

原件身份：

- Sun 官方源包 SHA-256：`407c9a89ab2b4ddd8d7000bdc1b895814a8a806ee56edadce6c29aba4b885f06`。
- 2012 PDF SHA-256：`643a51265a3088e028c19e5389035aeb5a2e7eb7b8f83e7e1b3027fc559cde4b`。
- OpenAI 全局 PDF SHA-256：`b4cc74c840c902494d589b51c8e9706490f37cf2735e69a0486122131c6b7446`。
- OpenAI Fourier PDF SHA-256：`6bc2448ff13557610112e91ae6e713d0b469588cd9e1e3f9b44c04fc422fd612`。

这些摘要标识少量明确科学原件，不是编译/审计缓存的逐文件内容扫描。许可证保留在 OpenAI 源包中，来源文件不为迎合本仓编译而改写。

Tao 零维记录的[严格区间重放与 155 标签图](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/experiments/tao-clique/README.md)和 [Fourier／Tao 固定候选向量表的 Lean 复核](exact-spectral-pair/README.md)分别保存区间图与精确 90 向量表的有限结论和完备性义务。

## 三基分类与九维种子覆盖的 Lean 来源

- Jinze Yang 的 [三基分类原包](triples-829bd858.tar.gz) 是上游提交 `829bd858785d2d36bb0b9033aa3e76ee8e8ed212` 的完整 Git 归档，含 20 个 Lean 文件、依赖锁、校验入口与 MIT 许可证，SHA-256 为 `0bd81e2c952d85a566c6c3179aca3c2413abd5a73a3b4f3af845f49c34a50f30`。`MUBTriples.mubTriple_classification` 的输入是 `TripleCertificate`；`MUBTriples.no_four_mubs` 还接受 `NoQuartetThroughFourierFamily`。此项保全另一条组装路线，直接的全域排除路线见上方 NoFourMUBS 入口。[固定定理](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/MUBTriples/MainTheorem.lean)
- [OpenAI 路线独立重跑的 Lean 包](seed-box-ad961ac5.tar.gz) 保存提交 `ad961ac581c92eb3186f8c2fcb10af61223a7173` 的完整 `lean/`、许可证、结果与审计说明，SHA-256 为 `033be3c8489df213eaa9c1a2d6a98483be3dde9f0040dd343e8ebcd9c0a21bd2`。它与本仓同用 Lean 4.35.0 和 Mathlib `56a00585`。`Mub.boxCert_sound` 证明，给定九维网格中心差、逐坐标半格约束和通过的整数测试，任意盒内点到复用中心的距离小于 0.032。其适用范围是旧路线的一项种子覆盖判据。OQ 4.35 [移植候选](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/d7ae062861ce8ad71a9e3ffdb7102f6bb5458da7/QatlibOpenQuestions/OpenQuestions/MUB6/SeedBoxDistance.lean)沿用原证明并缩小 Mathlib 导入范围；已核对 `Qatlib.MUB.SeedBox.boxCert_sound` 的完整命题及标准公理闭包。[BoxBound.lean](https://github.com/maximusrufus/mub6-certified-rerun/blob/ad961ac581c92eb3186f8c2fcb10af61223a7173/lean/Mub/BoxBound.lean)

## OpenAI 两篇论文必须分开

[全局最大数论文](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf) 的 Theorem 1.1 声称任意四基排除及 `N(6)=3`，依赖数学覆盖、机器算术/编译条件与完整 seed/A/B/C 执行。

[Fourier 配套论文](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf) 提供不同的精确证书；[官方范围说明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/266.md) 与真实 OAI Main 明确给 Fourier/`n≤5`，不是全局三基上界。ComparatorChallenges 的待匹配模板不是 OAI 实际证明。

原全局所需11项路径是七 C++、`verification/code/proof_run.py`、extraction、computation说明与REPRODUCE。固定 execution.tex 第119行确实命名 runner；[结构审计](../audit/README.md) 保留它。缺这些原件是原样复跑的缺口，不是数学反例；当前所得源包没有将其补成占位文件。

## 审核与登记深度

- 2012：固定 T0 和主张范围已经核对，代数证书是独立实现，不是全文逐行形式化。统一 QuantumAtlas 身份仍待真实匹配，不造 `qa_`，不以一般辅助成果预填整篇 coverage；成熟结果仍保留 Papers 归属。
- Sun：源输入/原程序和 §9.3/Appendix D 是本路线的一手依据；原生复跑、有限数据认证、解析域语义与完整 Lean 覆盖分别判断。C13 与 nonsetwise 包的存在不表示本研究已审核这些结果。
- OpenAI：已有直接核读 seed/completion/refinement/phase-cover/exclusion/execution/rounding 的研究记录，但完整机器实现、全部误差/全局实际执行与独立审阅未闭合。具体源审范围和更正证据留原 PR。

原运行结果、支持包精确4.34.1核验及未完成的五基端点构建是历史外部证据，不升级为本仓当前验证。大源快照、历史原日志与本轮验证记录按用户要求集中为可下载的[PR材料附件](../attachments/README.md)，不再依赖本机保全位置，也不展开成第二份长期进度库。


### Jaswal 的独立三基分类与计算存档

Jaswal 定理 1.3 给出三基属于 Zauner 构造的三阶酉对称判据；定理 1.2 中“每个三基均有这种对称”依赖附录 A.1 的计算假设。论文给出推论，可由此恢复任意四基的排除。[作者论文](https://manvirjaswal.github.io/papers/mub-triplets/jaswal-mub6-triplets.pdf) · [固定版本数据存档](https://zenodo.org/records/23991125)

已核对发布方 README 的 MD5，并从两个 ZIP 文件的中央目录读取 20,324 和 95 个文件条目。两份外层目录均无 `.lean` 文件；小包列有 Python、C、C++、Sage 和 PARI/GP 源码。发布方登记的压缩包分别为 2,184,930,783 与 12,549,738,174 字节。内部压缩记录未展开，当前证据用于定位可复查的独立计算路线。[PDF 指纹、逐包文件名摘要与核验范围](jaswal-triplets.json)
