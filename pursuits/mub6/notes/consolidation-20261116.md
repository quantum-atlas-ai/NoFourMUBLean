# MUB6 旧研究谱系、实验与附件归并（2026-11-16）

本次按用户指定的 S36 冷源收编授权，以 OQ `63e5b7ba3505a7c0ee032e3421782a1e167db0e7` 为固定比较基线。本文档/实验收编范围没有新增参与编译的 Lean 文件。已有形式化留在现行 main 和锁定依赖；历史合同、源证据与实验按实际差额保全。G30 标量核验中找回的两条定理、十个原始算术例子另交本轮独立形式化 PR，由协调者受控编译后记录实际采用，不混入本文档 PR 的编译范围。

归并操作状态：本次文档与实验范围已整理为 `consolidate-ready`；实际 OQ 集成 PR、最终 head、CI 与是否合入以本轮总报告为准，不以本记录预报合入。当前原题与科学边界继续见 [proof-plan](../proof-plan.md) 和 [absorption](../absorption.md)。

## 固定来源与谱系

旧仓统一为 `git@github.com:TMYTiMidlY/qatlas-lean-lib.git`，只读取研究路径和必要声明，不 merge 旧仓 DAG。完整来源 repo/ref/SHA/blob 与目标保存在逐文件账；七 tip 的远端保存和可达性另见 `docs/consolidation/legacy-lean-lib-20261116/` 总账。

| 固定来源 | 完整 SHA | 本题核对范围 |
| --- | --- | --- |
| 旧 Lib `pr603-fusion`；远端保存 `harvest/20261116/shared-wsl/backup-pr603-fusion-before-main-refresh-20261011` | `9aac7158eccfefde9b502de8b49d95f4b019579d` | 603 合同、研究附件、早期证书与差额 |
| 旧 Lib `collab/pr-707/leakage-spectrum`，原 main 可达历史 | `22f99fe2ae277b9e136e299a9ba46a298263731a` | MUB6 真实研究路径及现行提供者去重 |
| 旧 Lib `collab/pr-707/spectral-repair`，原 main 可达历史 | `a22cf64fb546c6aae452763d7a855325c12ae932` | 同上 |
| 旧 Lib `migration/manuscripts-20261018-814`，原 main 可达历史 | `168d11afc353264b397975f6ab879d6239170feb` | 后继合同、正式接口、研究与来源版本 |
| 旧 Lib `pursue/lchs-horner-loop-20261017`，原 main 可达历史 | `1c806a4461dcb9ca7dbfc40bbc2ba896ef2e2d1d` | 与 168d 等重复源逐 blob 保留别名，不重复采用 |
| OQ `harvest/20261116/inspur/harvest-adapted-v435-step1-pre-sync-20261112` | `c107f0492cf2209ab0b01f3adf75a5cbef2223ba` | 大底座中的本题代码、合同、回归和研究材料 |
| OQ `harvest/20261116/inspur/main-repo-v435-wip-20261112` | `3aeca1bbcab7623746b01267a09754a4d70d5fcc` | 同上，保留现行证明/API 修补 |
| OQ `harvest/20261116/shared-wsl/workers-oq-4-assess__portfolio-20261024` | `99fb1fba07d611842a7a88b28f4e8a07b97734cc` | S43 移交的两份 MUB6 题内旧文 |

同仓固定来源由本轮 OQ 集成分支保留 ancestry；ours merge 只保谱系，不等于旧树内容全部采用。原研究讨论仍按 #603、#631 等旧 PR 追溯，本次不恢复旧轮次的执行或派发权限。

## 逐文件、完整声明与消费者

1594 条原绑定包括 **924 条 Lean 路径绑定、468 条生成 API 镜像、202 条非 Lean 材料绑定**。924 条中有五条在固定 tip 已退出、blob 为 nil，属于历史删除记录；其余 **919 条为实际存在的 Lean 源出现项**。不能把 nil 记录当作缺失 Git 对象，也不能把跨源重复出现次数当作新增模块数。

919 条实际源中，864 条含具名声明，完整核对 6350 份具名声明的书写签名、variable 上下文及实际提供者；另外 55 条是入口或匿名消费者模块。匿名回归另核 1556 份完整合同。具名和匿名账最终均无未决合同。旧根名、`PureStateMath`、无偏基、图/Gram 及论文闭包的提供者迁移按实际源码解析，不因旧模块名未词法命中便把通用模块算成 MUB6 新定理。

现行提供者包括 Public 的 `Qatlib.Concepts.UnbiasedBases`、`Qatlib.Papers.MUBCompletion26` 等闭包及锁定 Dev 的 `Mub6LocalT0` 等存量问题接口；问题专属后继由本仓 `QatlibOpenQuestions/OpenQuestions/MUB6/` 和严格 `verification/` 消费。基线实际锁定 `QatlibDev@75531e7f30d91c2d2e061759cf837a4cc20d8429`、`Qatlib@54be86d5c90743cd9902e9e8dd2f88b04bbcfd11`。本轮未改锁，不把书写合同比较或历史编译写成 Public-only 解耦或新的 Lean 编译证明。

468 条 `docs/lean-doc/concept-map` 生成镜像没有回拷。202 条非 Lean 来源出现项中，127 条不同科学正文版本按历史身份保留，53 条已有相同 blob，12 条仅根名/末尾空白适配，五条全局评价由已合入的 S43/#447 承接；大型 PR603 附件及四个同 blob 别名按下面的逐成员索引承接。这些分类是来源出现次数，实际选定材料另按唯一目标计数。

## 附件精细抽取与重复文本裁剪

原 `PR603-preserved-research-materials.tar.gz` 为 **47,962,705 字节、8515 个成员**，blob 为 `ad0b43e3dd96e93a29fa214d348036ccc12f0bba`，SHA256 为 `c4d581dd2a6aa2a91b1c90d8eea8a85a9e75fcb5a9400a51b8b3ee5f07bcedf6`。本轮没有整包回拷，也没有复制其中的上游通用库、生成镜像、编译日志或调度环境。8515 个成员逐项登记名字、大小、哈希和裁决，原包继续由固定旧仓对象恢复。

独立复核选中的 151 份 Lean scratch，逐原 tar 成员核哈希及目标文本，再与 main/锁定提供者的 1281 份具名声明、398 份匿名合同对应。已有科学合同、现行证明修补、固定数据消费者和来源别名只保留索引承接，不携带重复 `.lean.txt`。147 份重复文本已通过 **`gio trash`** 移入官方回收站，共 2,071,995 字节；原成员记录与源哈希全部保留，目标更新为当前 OQ 路径、锁定 provider 或不可变原包引用，没有悬空文件目标。

只保留四份有明确科学历史边界的源文本：

- [CanonicalPolynomial](consolidation-20261116/archive-members/archived/research-scratch/CanonicalPolynomial.lean.txt)：首个固定 canonical triple 的长代数证书作为未验证替代路线保存；第二个 `canonical_norm_obstruction` 在 `:= by` 后直接 EOF，**不是完整 Lean 证明**，不能因没有 `sorry` 就声称有效模块。
- [DirectRowProbe](consolidation-20261116/archive-members/archived/research-scratch/DirectRowProbe.lean.txt)：旧 `RowPass` 使用 `a < b`，现行版本使用 `a ≤ b` 并由 `all_rows` 消费。这是模型/合同演进记录，不回退当前更强检查。
- [GlobalStageCRegressionProbe](consolidation-20261116/archive-members/archived/research-scratch/GlobalStageCRegressionProbe.lean.txt)：有限图反例区分三角形、单个六团与完整 `TwoSixPattern`；不是物理 MUB 反例或完整候选覆盖。
- [OriginalScalarAuditProbe](consolidation-20261116/archive-members/archived/research-scratch/OriginalScalarAuditProbe.lean.txt)：G30 两条具体标量定理及十个算术例子。另一同字节副本只保留源别名；正式恢复另走本轮形式化 PR。

旧量化证书中九个合同仅多带未使用的 `hr` 或 `hNx1` 前提，去掉该前提后完整剩余签名与现行相同；这表示当前定理更强，不是漏掉旧成果。`RawPair.Contains` 的两项差异是 field notation，图定义的 `symm` 是结构 API 适配；这些判断和原始完整合同均保存在独立复核账。

裁剪后选定材料为 115 个实际存在的唯一目标，其中 79 个原包成员继续以科学材料保留，四个为上述历史 Lean 文本；其余已覆盖成员仍由完整成员账追溯。此数不含本次新增归并记录及七份机器索引，不表示 115 项新数学成果。

## S43 移交、实验与二进制核验

`99fb1fba07d6` 中两份题内差额已分别保存为 [旧 README](consolidation-20261116/history/99fb1fba07d6/README.md) 和 [旧题卡](consolidation-20261116/history/99fb1fba07d6/S4-OPEN-MUB6.md)，源 blob 分别为 `29d190a7f9c68492e0bdc9c6404e74db3d055665`、`4f35693a7d5c2a9d6c5085d0bb9dcd6b512883df`。其旧评价不替换当前评级；该来源的全局评价继续由 S43 保存。

20 个采用的 Python 均通过语法解析。实际 `openai_execution_audit` 的 20 项测试通过，验证输入格式、必备原件、失败记录、fallback 和来源链的拒绝/接受行为；它们不是对原全局运行的认证。`no-grid-exact-checks.py` 的本轮输出覆盖精确有理裕量和八个有限矩阵恒等式，输出明确保留 `continuous_coverage_formalized=false`、`lean_run=false`、`four_basis_exclusion=false`、`user_host_execution=false`。没有把语法检查说成全部原实验复跑，也没有启动归档内的调度脚本。

另核六份原始二进制来源：上述仅建索引的大型 PR603 tar，以及五份实际采用的原始 zip/tar（metadata、PR631、OpenAI 固定源、Sun 固定源、PR603 convergence tail）。采用的五包逐字节核源，zip CRC 和 tar 成员结构核验通过。另有六份科学 JSON gzip 完整解压、解析并记录压缩/展开哈希。因此“六份原始二进制来源”与“11 个目标二进制容器（五包＋六份 JSON gzip）”是不同统计口径。容器完整、JSON 可解析不认证里面的数学结论。

G30 源文件 SHA256 为 `f3cbac2c7e6abef2d1d7d9d55ad01afd41023e3cc8ac0c05e4aa348fd3676263`。其 `pi_literal_error` 绑定真实 `Real.pi` 和原 binary64 字面量对应有理数；`signed_addition_surplus` 在 `scale ≥ 1`、`quotient ≥ 0` 下核对有符号加法的标量余量。与固定 `openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` 的 `rounding.tex` 的 `round:pi-error`、`round:ell-upper-code` 一致，未发现由这两项导出的勘误。当前 G30 题内合同确已声明这一持久消费者，但源码在 main 丢失，故交独立形式化 PR 恢复；这仍不证明 IEEE754 指令、编译器、七份 C++ 原件、完整 runner 或全域计算。

## 逐题归并表

| 具体内容 | 适合加入基础库或论文库的内容 | 目标库归属 | 来源性质 | 是否已处理（入库意愿 vs. 实际进展） |
| --- | --- | --- | --- | --- |
| MUB6 完整基模型、有限图/Gram、固定邻域量化、保根覆盖及 Stage A/C 合同与严格消费者 | 已晋升的无偏基、图/概率和论文闭包继续由现行锁定源码提供；本轮无重复晋升候选 | 留在开放问题研究库 | 从现有形式化成果中抽取 | 不重复入库；6350 具名及1556匿名合同已在 main/锁定依赖承接 |
| 不同研究正文、S43 两份题内旧文、精确实验及附件科学差额 | 无；历史/有限诊断不替代一般四基不存在性证明 | 留在开放问题研究库 | pursue 原有提案 | 不入库前三层；本轮按源哈希恢复、去重并保留残余 |
| G30 实际 π 字面量误差、有符号加法余量及十个原始算术例子 | 原题来源专属核验，不据此增列通用基础库或整篇论文覆盖 | 留在开放问题研究库 | 从现有形式化成果中抽取 | 另张形式化 PR 受控验证后采用；本文档 PR 无新增编译 Lean |

## 残余、验证边界与恢复

原目标仍是任意四组完整 ONB、全部相互无偏约束下的四基不存在性，不改成一个 Sun 邻域、固定 T0 或离散相位子题。完整连续候选覆盖、同源保边、实际图排除、全根接受树、原始程序/机器舍入与完整执行来源链的缺口继续存在。有限原生 PASS、局部常量界和条件接口均不替代这些全称义务；本仓未完成其独立核验，也不能由此宣称原公开数学结论被反驳。

本轮没有新独立 assess A，没有扩大论文 formal coverage，也没有自动续研或发起 Dev 晋升。归并后默认不推荐自动续开；仅在 assess 有新证据并明确推荐且仍在授权内，或用户手动指定继续后，先核最新 main、现行四层代码、依赖锁与本次来源账，再确定剩余义务。

适用仓库静态/测试门禁及远端 CI 在本轮集成 PR/总报告记录。已有锁定源码和历史编译只用于来源对照，未冒充本次完整 Lean 构建。后续晋升入口：本轮文档/实验范围无新增候选。

可携带证据：[逐文件来源](consolidation-20261116/source-map.json.gz)、[8515 成员索引](consolidation-20261116/archive-member-index.json.gz)、[具名合同](consolidation-20261116/s36-contracts-final.json.gz)、[匿名完整消费者](consolidation-20261116/s36-anonymous.json.gz)、[151 份 scratch 独立复核](consolidation-20261116/s36-archive-peer-review.json.gz)、[官方回收站裁剪回执](consolidation-20261116/s36-trim-receipt.json.gz)、[原始二进制与科学 JSON 容器核验](consolidation-20261116/s36-binary-verification.json.gz)。本次生成的七份机器索引 gzip 使用 `mtime=0`，压缩/展开哈希由任务侧 `s36-summary.json` 固定。
