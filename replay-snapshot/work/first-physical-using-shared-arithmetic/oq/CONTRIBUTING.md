# 贡献指南（Contributing to QuantumAtlas Open Question）

欢迎向 `qatlas-open-question` 贡献开放问题、数学推导、计算实验、Lean 4 形式化证明及独立评价。开始贡献前，建议先阅读 [README.md](README.md) 了解仓库快速上手与结构，阅读 [AGENTS.md](AGENTS.md) 了解执行与跨仓边界，阅读 [skills/README.md](skills/README.md) 了解角色分工。长期原则与术语见 [ADR](docs/adr/README.md) 和 [GLOSSARY](GLOSSARY.md)。

<a id="research-contributions"></a>
## 研究贡献 PR 的通用规范

本仓接受人类及任意 harness、自有 skill 产生的研究贡献。贡献者遵守问题身份、科学主张、来源、验证与权限的公共约定；`qatlas-pursue` 是可选的自主研究执行方案，不是投稿资格。研究贡献沿用 `[pursue] <具体主题>` 标题，评价沿用 `[assess]`，这些类别说明 PR 的用途，不证明作者调用过同名 skill。

每次贡献以一个主 PR 承接。正文保留 `## 研究贡献登记`，采用以下固定字段；详细材料的名称、格式与研究方法由贡献者按实际需要选择：

| 字段 | 内容与来源 |
| --- | --- |
| 问题 | 对应问题卡链接及稳定 `slug`；题名取卡片完整 `title`，中文名取 `title_zh`，不另造身份 |
| 贡献范围 | 本 PR 对原完整命题贡献的范围、累计结论及未解决部分；比较目标 `main` 与当前 PR，不把局部成果改称整题完成 |
| 材料与验证 | 推导、实验、证明或其他可长期回读的材料链接，以及准确源提交、实际检查和未核范围；数学证明与 Lean 覆盖分别说明 |
| 评价入口 | 适用独立评价链接、被评范围、源研究 PR 及完整 SHA；没有适用评价时写未评价，旧版本/其他范围仅作历史来源，自评单独标明，不自行填写正式评级 |

仓库、PR 编号、当前 head 以及 Draft、关闭和合并状态由平台提供。公共记录只保留成果、固定来源与核验事实。运行环境与内部编排只用于执行侧协调，包括机器、工作目录、模型、harness 和私有会话。现有状态标记只在发布相应状态时使用，平台记录无法证明有人仍在执行研究。

同一贡献切换模型、harness 或研究能力时继续维护原 PR；同题的独立贡献可经协调并列多个 PR，保留各自范围与版本。形成长期研究材料时，由归并者维护该题唯一工作区入口并链接实际材料，不要求贡献者重排为 `research-drafts/`，也不要求每轮让研究稿与 Lean 同步。涉及正式 Lean、依赖或合同的修改仍执行适用门禁，原约定形式化、独立评价及 `A` / `review-ready` 条件保持。

题目与评级是公共格式：独立评价继续使用[统一呈现](skills/README.md#assessment-format)，来源和被评版本可回查；研究贡献登记、网页收录、成果归并与整题完成分别判断。网页只需消费这些公共字段及来源链接，不以特定 harness、skill 或内部材料布局作为准入条件；本规范不表示站点采集器已经接入，也不新增网站工程、数据库或自动评级。

使用本仓默认方案时，可单独进入 [qatlas-pursue 的贡献登记流程](skills/qatlas-pursue/SKILL.md#registration)。[登记命令](scripts/README.md#pursue-register)和 CI 使用同一校验，交付及整合前须核对当前远端版本。完整研究交审按[评价入口校验](scripts/README.md#review-ready-evidence)提供证据。

<a id="delivery-and-checks"></a>
## PR 类别、提交前检查与交付规范

### 1. 常用贡献类别与分支约定

下表列出常见用途，不是工具校验的类别白名单；自定义类别无需与已安装的 skill 同名。采用本仓 `consolidate`、`pursue` 等 skill 时，成果 PR 仍按对应 skill 使用明确的用途标注；研究贡献的题卡绑定与登记要求保持。

| 贡献类型 | PR 标题前缀 | 分支命名建议 | 适用入口与规范 |
| --- | --- | --- | --- |
| 提出或重新界定开放问题 | `[frame] <具体主题>` | `frame/<slug>` | [qatlas-frame](skills/qatlas-frame/SKILL.md) ｜ [问题目录说明](questions/README.md) |
| 开放问题探索求解与形式化 | `[pursue] <具体主题>` | `pursue/<slug>` | [上文通用规范](#research-contributions) ｜ [qatlas-pursue](skills/qatlas-pursue/SKILL.md) |
| 论文手稿撰写与修订 | `[manuscript] [<topic>] <具体主题>` | `manuscript/<topic>` | [专题 PR](docs/research-to-manuscript.md#topic-pr) |
| 独立科学评价与定级 | `[assess] <具体主题>` | `assess/<topic>` | [qatlas-assess](skills/qatlas-assess/SKILL.md) ｜ [评价表规范](skills/README.md#assessment-format) |
| 阶段或完整成果归并 | `[consolidate] <具体主题>` | `consolidate/<topic>` | [qatlas-consolidate](skills/qatlas-consolidate/SKILL.md) ｜ [逐题归并表约定](skills/README.md#consolidate-pr-format) |
| 流程、文档或脚本工具改进 | `[workflow] <具体主题>` | `workflow/<topic>` | [流程修改交付约定](#process-change-pr) |

### 2. 本地校验与异步 CI

提交并推送 PR 前，先按[工具安装说明](scripts/README.md#build)在隔离环境安装 `qatlib-oq` 及其固定版本的公共 `qatlib-tools` 依赖，再按实际改动范围运行对应检查：

克隆、推送本仓和查询 PR 使用 Gitea 凭据。公共工具和 Lean 包从 GitHub 拉取，网络受限时使用同一套[按次加速配置](README.md#github-acceleration)。

通用环境、缓存、资源池及 `module` 导入边界统一查阅 `qatlib-env docs`。本地重任务按 [Agent 约定](AGENTS.md#first-checkout-and-build) 安排。升级依赖前核对上游实际合入版本、镜像状态及 R2 缓存，再定向升锁并验证。OQ 根包上传使用专属缓存写密钥。

```bash
# 使用已安装本仓包与固定公共工具的隔离 Python 环境
# 文档、题卡和脚本工具的快速校验
python3 -B -m qatlib_oq.ci_static
PYTHONPATH="$PWD/python" python3 -B -m unittest discover -s python/tests -p 'test_*.py'

# 按需恢复缓存并验证受影响的 Lean 模块
qatlib-oq lint --prepare-only
qatlib-env run --no-prepare -- lake build <Mod>
```

正式 Lean 源码必须保持 `leanprover/lean4:v4.35.0` 工具链、`QatlibOpenQuestions` 包名、精确依赖锁、`autoImplicit = false`、严格 `Tests` 及公理白名单 `{propext, Classical.choice, Quot.sound}`，不得使用 `sorry`、`admit`、自定义公理或 `unsafe` 绕过。改动 Lean、依赖锁或合同后，验证受影响的模块与严格消费者，提交源码、Tests 和可复用探针。普通 PR 保留顶层 `QatlibOpenQuestions.lean` 与 `verification/QatlibOpenQuestionsTests.lean` 聚合入口。

Lint 和 Build 提供异步反馈。等待 Runner 时可继续研究、局部验证和草稿交付。适用的本地基本校验完成后，可按授权合入 `main`，并在 PR 记录实际受测范围、未实现或未验证部分及远端状态。仅当基线变化实质影响本次改动或产生冲突时同步主线。合入后发现静态或编译错误时，附失败提交和作业链接跟进修复。

<a id="process-change-pr"></a>
## 流程修改的 PR 交付

OQ 不维护 PR 标题类别白名单，也不要求类别必须对应已安装的 skill。普通 PR 可按实际内容选用清楚的标注；`consolidate`、`pursue` 等典型 skill 的成果须遵守各自 `SKILL.md` 中明确的标题标注约定。流程、文档与工具改动按实际目的整包交付，不按文件类型拆分为不同身份；`[workflow] <具体主题>` 与 `workflow/<topic>` 是这类改动可采用的写法，不构成通用类别限制。题卡绑定、研究登记、验证及合并授权仍按各自约定执行，标题标注本身不授予权限或证明验收通过。

实施流程或工具改动前，应核对适用的 [ADR](docs/adr/README.md)，在授权范围内同步更新操作规范、实现与检查。涉及学术底线、跨仓权责或用户确认边界的实质调整须经用户确认后按 ADR 追加演进；交付前须核对文档、实现与适用检查是否一致，并如实写明尚未实现或尚未验证的部分。流程、文档或工具规则的修改默认在功能分支上通过 PR 交付。改动方案获用户批准实施后，提交、推送和关联 PR 更新按当次任务指令或 `AGENTS.local.md` 中的个人偏好执行；没有明确自动交付偏好时，完成检查后保留可审阅的本地结果并说明下一步。

若当次任务指令或 `AGENTS.local.md` 偏好选择自动交付，上述授权涵盖当前任务范围内改动文件的提交、分支推送以及 PR 正文与评论更新；没有该选择时不从流程规则推导提交或推送授权。无论由谁触发交付，都不包含合并 PR 或发布版本。推送完成后，须读回远端提交与 PR 状态以核实交付结果：尚不具备合入条件时保持 Draft；若推送失败，则保留本地工作区现场并如实报告。投向上游仓库（GitHub `qatlib-dev` 或公开库 `qatlib`）的 PR 还须遵守 [跨仓状态约束](AGENTS.md#cross-repo-boundary)，不得在追加修复时擅自切换其 Draft/Ready 状态。

<a id="pr-cumulative-report"></a>
## PR 正文与推进评论

PR 正文用于持续回答“本 PR 合入目标分支会带来什么”：以已核对的目标分支（通常为 `main`）及其确切提交为基线，整合阐述整个 PR 的变更动机、来源、范围、累计成果、当前结论、关键缺口与证据入口。追加提交后须同步更新这份完整说明，既不只保留最新一轮增量，也不把正文写成逐轮堆叠的流水账；篇幅以读者能够清楚理解累计影响为准，不作硬性简短限制。

推进经过、判断变化与历史记录按轮次追加在 PR 评论中，详细推导、实验数据与完整证据则归入所属研究工作区。整合更新 PR 正文时，不得删除他人贡献、必要来源或固定历史证据。当目标分支发生变化时，须重新对账累计影响；评价 PR 的评级差异同样按 [目标分支基线规则](skills/README.md#assessment-format) 计算，而不以同一 PR 的上一轮结果为基准。
