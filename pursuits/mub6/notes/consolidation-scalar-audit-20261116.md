# MUB6 原稿标量审计的形式化恢复

本轮恢复当前 [MUB6 合同 G30](../card.md) 已经登记、但在现行源码中遗失的两条具名定理与十个有限算术例子。原卡所写 `verification/Tests/MUB6OriginalScalarAudit.lean` 是历史路径；本次采用现行四层目录与严格 verification 目录，不改变原题终点。

## 固定来源与模型

- 审计基线：`63e5b7ba3505a7c0ee032e3421782a1e167db0e7`；随后无冲突同步 `16b4d63cf711eea5bd4261d543cb2fae3f526b7d`，完整门禁后再同步 `fd1c2a5bcde07640ca4511087c6fbb7f651296b2`。这些主线推进没有修改任何 Lean、工具链、依赖锁或门禁实现；最后的文档更新另做当前静态及 Python 检查。
- 旧仓：`git@github.com:TMYTiMidlY/qatlas-lean-lib.git`；固定提交 `9aac7158eccfefde9b502de8b49d95f4b019579d`，实际远端保存引用为 `refs/heads/harvest/20261116/shared-wsl/backup-pr603-fusion-before-main-refresh-20261011`。
- 原包：`OPEN-QUESTIONS/mub6/attachments/PR603-preserved-research-materials.tar.gz`，Git blob `ad0b43e3dd96e93a29fa214d348036ccc12f0bba`。
- 两个完全相同的包内来源是 `archived/research-scratch/OriginalScalarAuditProbe.lean` 与 `legacy-task/lean/MUB6Research/Tests/MUB6OriginalScalarAudit.lean`；均为 2294 字节，SHA256 `f3cbac2c7e6abef2d1d7d9d55ad01afd41023e3cc8ac0c05e4aa348fd3676263`。
- 被审原稿是 `openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` 的 `rounding.tex`，归档原文 SHA256 `54b87719eaae698f2652dbdb118a3ebb2a0bc98f8648826347ed4f7aa49042a8`。`round:pi-error` 与 `round:ell-upper-code` 对应下述具体标量义务。

本轮没有以旧 Lib tip 作 merge 源，也没有复制通用上游 Lean 源树。同步 main 时继承了上游 #449 已带入的五个旧 tip 祖先关系；这与本轮直接合并旧仓不同，完整来源图由配套文档 PR 的 S17 总账登记。历史原稿、失败/成功日志和其他探索由配套文档/实验收编 PR 的逐成员账保留；该账中的未完成 `CanonicalPolynomial` 不是本 PR 的输入。

## 正式采用与严格消费者

[OriginalScalarAudit](../../../QatlibOpenQuestions/OpenQuestions/MUB6/OriginalScalarAudit.lean) 保存两条问题专属标量定理：

1. `pi_literal_error` 直接比较实际 `Real.pi` 与原稿所给 binary64 字面量的精确有理值 `884279719003555 / 281474976710656`，证明绝对误差严格小于 `1225418 / 10^22`。
2. `signed_addition_surplus` 在 `scale ≥ 1`、`quotient ≥ 0` 下，证明原稿带符号相加误差预算的实数 surplus 不等式，完整保留 `1/10^300` 项、全部常数及输入假设。

[严格回归消费者](../../../verification/QatlibOpenQuestionsTests/MUB6OriginalScalarAuditRegression.lean) 包含两条完整类型消费者，以及原来的十个有理比较、组合数与常数核验例子。数学声明、证明与原例子保留；适配仅为正式 namespace、当前目录、文档和显式 `autoImplicit false`。两条 `#print axioms` 诊断交由现行公理门禁执行，不当成额外数学成果。

这些结果确认原稿中的指定实数不等式，没有发现对应原稿常量的反例或勘误。它们没有证明 binary64 指令、编译器降低、误差传播的前置机器操作、搜索执行、全域覆盖，或 `N(6)=3`。原题完整覆盖和执行语义义务保持。

| 具体内容 | 适合加入基础库或论文库的内容 | 目标库归属 | 来源性质 | 是否已处理（入库意愿 vs. 实际进展） |
| --- | --- | --- | --- | --- |
| 实际 π 与固定有理字面量的误差界、带符号相加 surplus 及十项有限常数核验 | 暂不抽象出通用闭包；全部常数与原稿 G30 直接绑定 | 留在开放问题研究库 | pursue 原有提案，从保全成果中恢复 | 不入库前三层；已落地问题专属模块与严格消费者，适用完整门禁以集成 PR 记录为准 |

## 依赖、验证与集成状态

实际基线仍直依 `QatlibDev@75531e7f30d91c2d2e061759cf837a4cc20d8429`，并锁定 `Qatlib@54be86d5c90743cd9902e9e8dd2f88b04bbcfd11`、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。本轮没有升锁或完成 Public-only 解耦；新增模块直接使用锁定 Mathlib。

受测数学 head 为 `d5d1c0bb86988a98252c268d0c840d7d7fd94d0b`：两模块组合编译通过 2291 build jobs；完整门禁通过 12958 build jobs、6653 文件 lint，以及 200778 声明的 sorry-free / axiom audit。另对新增两个模块定向执行审计，两条具名定理通过；十个原匿名算术例子和两个完整类型消费者已经由严格 verification 编译检查。全部命令 exit0，均为本轮实际执行，不继承历史 `22053c34` 的结论。

门禁后的同步与修订只涉及文档及其他题历史实验；全部 Lean、锁及门禁实现与受测 head 相同，两个新增 Lean 文件另有逐字节哈希证明。当前操作状态为 `consolidate-ready`；平台保持 WIP Draft，待最终 head 的适用远端 CI 成功才交审。实际 PR/head、最终静态与 Python 结论、受测输入哈希和完整命令由集成 PR 及任务回执绑定，尚未记作 integrated。

全部本地 Lean 操作通过 `qatlib-env` / `qatlib-oq` 串行执行，参数为 `--jobs 3 --lean-threads 2 --memory-budget 20GiB --heavy-jobs 1`；共享构建池及实际 Lean cgroup 另有 20 GiB、禁 swap、CPU 300% 硬限制。共享池排队不绕过配额。

没有新的前三层晋升候选，也不据此重新评级或自动续研。实际合入前仍属于拟采用；仅在适用 assess 建议与现有授权允许，或用户明确指定后，再从最新 main 核其采用和原题剩余义务。
