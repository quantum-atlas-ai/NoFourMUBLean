# MUB6 研究材料附件（603 / 631）

按用户要求，补充材料直接随原 PR 上传，不再依赖本机目录。它们是一次封存的研究/交接附件，不是新增进度数据库、有效论文登记或证明前提；不要自动执行归档内脚本。

| 附件 | 内容 |
| --- | --- |
| [历史复现材料：完整保全材料](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/attachments/PR603-preserved-research-materials.tar.gz) | 8515 个普通文件成员（含范围清单）：迁移前任务及原归档、历史研究文本、固定 OpenAI 上游3395个Lean原模块与许可证、验证证据/支持材料，以及本轮实际成功和失败日志 |
| [历史复现材料：待绑定论文记录](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/attachments/PR603-metadata-pending.zip) | 三篇论文共27个结果标签、18条拟议实际引用、最小规划路由提议、结构诊断及恢复说明；缺真实QuantumAtlas ID，**不是有效metadata** |
| [历史复现材料：631 补充研究材料](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/attachments/PR631-preserved-research-materials.tar.gz) | 359个普通成员（含CONTENTS清单），固定源原件、路线/独立审阅、历史成功及失败验证输出，以及未入正式库的完整ONB三基候选；1,616,670字节。原631提交历史另通过合并提交保留，不用附件替代源码 |

正式研究合同、模型/证明和严格消费者仍由[研究入口](../README.md)及其链接维护；固定小论文原件另见[来源包](../sources/README.md)。当前主张和验收证据以[PR #603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)为准。

## 归档与验证边界

- 固定 OpenAI 原源版本：`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`；原件与许可证保留，未为适配本仓库而改写上游源码。
- 保存内容不含工具链、Mathlib/依赖/uv缓存、编译与原生二进制、运行锁、凭据或私有客户端会话。历史原文件内的环境路径只是原始记录，不是继续工作的依赖。
- `current-validation/` 中日志分别绑定其实际受测版本；`48754166a05fc7bd338271f6c079384dab3d9543` 的相关49模块及30严格Tests、GOALS结构、Python工具自测通过（987项、44跳过）。完整门禁仍在三篇真实metadata缺失处退出2，后续全库审计未执行。
- 631附件的来源head为`6de6bec9da64c914cc52d5e1ebd02728c8283b2d`，只收科学文本/原件及历史验证输出，不收原始API树/PR快照、过时整份GOALS提案、依赖/工具链/编译产物、锁、凭据或私有会话。`CanonicalThreeCandidate.lean`保留探索身份，不纳公共import；正式下界复用603构造与新的完整模型桥，不重证该候选。
- 附件中的原审阅/日志不继承为新组合验证；旧合同、源码、来源主张与实际内核验收分别判断。本轮证据仍只记两PR。
- 封存附件不补齐原OpenAI全局执行/机器算术合同，也不补齐Sun全候选覆盖，不能据此声称任意四基排除或 `N(6)=3` 已认证。此前两 PR 的继续研究/Draft 记录是封存时的历史状态；当前 #603 按[吸收清单](../absorption.md)整理成果，实际准入与合并状态以原 PR 为准，#631 融合后的讨论仅作历史引用。

## G32–G34 收敛补充材料

[历史复现材料：PR603-convergence-tail.tar.gz](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/attachments/PR603-convergence-tail.tar.gz) 保全此前未进旧附件的
G32–G34数学草稿、生成脚本、精确有限实验、历史编译失败/成功输出及独立静态审阅结论。
大小76,867字节，共142个普通成员（141份科学文本加MANIFEST.json），
SHA-256为 `c88d14f510fba42d1e94f719de61b0d4fccbb213be510143473021abd8a7dfe8`。
包内MANIFEST逐项标识来源相对路径、字节和摘要；这些是科学材料身份，
不涉及编译缓存或审计缓存的内容扫描。归档已经逐成员回读，但归档存在不等于证明通过。
未包含 `.olean` 等编译产物、依赖、锁、凭据、私有review执行对话/提示或失败的传输中间串。
最终静态审阅报告保留其“未运行Lean、未审完全部证明”的真实范围。

此前聊天附件的 [数学内容](../routes/grid-free-full-matrix-draft.md) 已整理为可读路线，
[历史复现材料：有限验算脚本](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/experiments/no-grid-exact-checks.py) 与原件逐字节相同：
5,488字节，SHA-256 `9aa95aaac1ac82f50387524da7b6fa68a1b674b34f465ed2513e41cf61ed02bc`。
当前主机普通与 `-O` 模式的JSON均与原附件输出相同，6,624字节，
SHA-256 `1d094d30f647ef0c060a125ef00d255bc62537948cd3867eeca46906967a4d1d`。
原ZIP本身未作为逐字节副本复制到这里；重排后的路线不能以原Markdown摘要认证。
身份待绑定ZIP仍是历史草案；当前按照用户2026-10-12授权仅豁免真实
`qatlas_paper_id`，真实原文与部分覆盖已登记在同名正式meta及
`metadata/paper-id-waivers.json`，不得把此例外当作注册表已经签发身份。
其中更强全H/相位界仍是待验推导，不加入已证MUB父目标或论文覆盖。
