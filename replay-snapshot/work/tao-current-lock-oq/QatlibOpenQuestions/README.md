# 开放问题的 Lean 模块

优先窄 import 公开库 `Qatlib.Foundations.*` / `Qatlib.Concepts.*` / `Qatlib.Papers.*`，按实际锁定源码核对 FQN、完整类型和适用范围。当前直接依赖正式公开 `Qatlib@4e8ad0ff0c86d3f869146d488f93ab1a3eec961f`，无 QatlibDev 直接依赖；新增 Dev 接口仍只作开发候选，不新增直接依赖。消费新上游接口须等 Public 发布、R2 缓存就绪及 Qatlib 精确升锁，详见 [依赖与验证边界](../AGENTS.md#first-checkout-and-build)。Dev 元数据归属及实际改动交接见 [跨仓边界](../AGENTS.md#cross-repo-boundary)。

`QatlibOpenQuestions/{Foundations,Concepts,Papers,OpenQuestions}/` 按四层保存正式模块，开放问题专属的定义、表示桥、引理与主结论放在 `OpenQuestions/<OpenQuestionName>/`，真实消费者放在相应验证入口。目录采用合法 Lean 模块名，例如 `PQCLatticeQuantum`；正式源码按 [代码反向关联](../questions/README.md#code-links)关联题卡，问题目录按实际代码需要创建。

<a id="admission"></a>
## 准入与归属

其中 OpenQuestions 层接收开放问题专属模型、未对应已有论文的新结论及专用桥；代码归属不由发现它的研究分支决定。
可复用候选在本仓前三层维护，按 [维护分工](../AGENTS.md#library-ownership)交 Dev 接收；正式模块的分层与严格消费者检查见 [源码分层门禁](../scripts/README.md#layers)。

研究工作区链接实际来源、消费者和 FQN；Dev 的论文登记、审核范围与 coverage 以 Dev 的 `metadata/` 为权威，本仓保存实际候选成果与研究材料，见 [跨仓边界](../AGENTS.md#cross-repo-boundary)。

OpenQuestions 是正式问题专属 API，不是随证明成功清空或迁出的草稿区；原题未解不妨碍符合准入的辅助结果入库。依赖方向为 `Foundations ← Concepts ← Papers ← OpenQuestions`，同层及向前层依赖允许，前三层不反向依赖 OpenQuestions。
本目录公开数学模块不 import `pursuits`、TASK 或 Tests。需要跨问题复用时先核完整类型和合理归属，保持依赖无环。

正式源码遵守 [贡献约定](../CONTRIBUTING.md)：保留冻结语义与公开 FQN，使用固定工具链、公理白名单、严格 Tests 和当前版本完整验证。模块纳入 Git 并接入相应聚合 import；研究时逐 G 显式验完整合同类型与公理闭包，不能默认 Papers 的 Statement/答卷配对检查覆盖了本目录。研究合同和路线见 [pursuits](../pursuits/README.md)。持续严格 Tests 保留完整冻结类型的独立期望；审阅时仍须对照 canonical 合同和实际 FQN 核全部 binder、前提与消费者，不能只凭类型副本自身编译通过认定原合同一致。

## 已入库接口的维护

正式问题目录的 README 是定理使用入口：写明 import、namespace、主要声明的输入与结论、
范数/误差/资源口径，以及严格消费者的路径；用简短摘要说明适用边界，并链接研究包的唯一
详细数学状态、冻结合同和入库 PR。一般命题、受限模型与仅有解析推导的结果分别标明。
保持稳定目录名与公开 FQN，证明成功本身不触发迁往 Papers 或 Foundations；真正跨题复用
或论文归属变化时，再按各层准入规则整理。

整题研究与约定形式化完成后，经独立 assess 评为 A 才发布为 `review-ready`，由 OQ 的 qatlas-consolidate 归并；阶段性成果按 [吸收与交回](../AGENTS.md#absorption-policy)处理。

| 原约定终点成功入库的接口 | 可直接复用的结论 | 范围 |
| --- | --- | --- |
| [CouplingQsampleLifting](OpenQuestions/CouplingQsampleLifting/README.md) | 合法 reset/shift 源提升及不存在统一固定误差时间的反例 | D01 原负面终点；一般 CP 分类、电路费用及解析加强的形式化仍保留 |
| [TrotterDissipation](OpenQuestions/TrotterDissipation/README.md) | 有限成功族的条件数上界、规范分支达到性及正共同缩放不变 | 精确未知单份输入子终点；原交换子、耗散判据、实际指数与付费线路残余保留 |

OQ 仓内归并与向 Dev 晋升按 [维护分工](../AGENTS.md#library-ownership)分别交付。吸收建议和正式交回的权限、输入保护及工件落点见 [根吸收政策](../AGENTS.md#absorption-policy)；按 [交接操作](../skills/qatlas-pursue/references/workspace-and-pr.md#handoff-marker)发布，Dev 接收者独立核验上游候选。
入库仅认证实际声明及其适用范围；问题层面的未完成终点与恢复入口遵守
[当前数学状态](../pursuits/README.md#current-state)，不因辅助成果入库而关闭。
