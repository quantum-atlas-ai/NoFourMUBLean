# OQ Agent 指令与项目核心约定

先读本页、[README](README.md)、[贡献指南](CONTRIBUTING.md)、[研究流程](skills/README.md)与[本地偏好](#agents-local)。[ADR](docs/adr/README.md)记录根本决定，[领域词表](GLOSSARY.md)定义共享术语。

**共享工具、构建、Runner、晋升及协作规则以最新线上版本为准，不沿用旧记忆或过时副本。** 工具规范见 [qatlib-tools 站](https://quantum-atlas-ai.github.io/qatlib-tools/)与[公开仓 `main`](https://github.com/quantum-atlas-ai/qatlib-tools/tree/main)，本仓门禁见 [Gitea `main`](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/branch/main)（本地先 `git fetch origin main`）；运行用锁定版本，以 `qatlib-env docs` 核对。

英文用 `open question`／`open questions`，中文称“开放问题”；文献原题、历史引用、仓库与 Lean 库名、公开声明及 Dev unit 编号保持原样。

<a id="agents-local"></a>
## 仓内本地偏好（`AGENTS.local.md`）

`AGENTS.md` 存共享底线，个人偏好写在 `./AGENTS.local.md`（自然语言，`.gitignore` 忽略，不进提交或 PR）。顺序：本树 `./AGENTS.local.md` → 次级 worktree 缺失时读主检出 `$(git rev-parse --git-common-dir)/../AGENTS.local.md` → `~/.agents/AGENTS.local.md`（前者优先）。

硬件、预算、路径与排障经验记入本地文件，不改 `AGENTS.md`；结构化配置看 `qatlib-env docs`。不得覆盖红线或扩权，旧经验不是重任务许可。偏好涵盖溯源、Git、Lean、节奏、润色工具及其他个人规则。交互式可提问并写入主检出；非交互与无人值守严禁等待，缺省取安全默认值。不强制公开溯源、不抓取隐私，不加 AI co-author。

<a id="document-review"></a>
语言润色与语义核对参考[文档写作说明](docs/document-review.md)。

<a id="process-change-pr"></a>
### 流程修改的 PR 交付

流程、文档与工具改动在功能分支经 PR 交付，无类别白名单；细则见[贡献指南](CONTRIBUTING.md#process-change-pr)（不含合并或发版）。

<a id="pr-cumulative-report"></a>
### PR 正文与推进评论

正文以目标分支及确切提交为基线写累计影响并随提交更新；过程写评论，证据留工作区。见[贡献指南](CONTRIBUTING.md#pr-cumulative-report)。

<a id="retire-superseded-pr-branches"></a>
### 关闭被取代的 PR 与清理分支

后续 PR 已在主线承接结果，且旧 PR 无需继续使用时，默认将关闭旧 PR 和删除对应的本仓远端功能分支作为同一项维护。取得相应授权后，在旧 PR 记录承接入口，保留正文、评论和固定来源，再关闭 PR。删除分支前确认没有并行写入或其他用途，并从独立于该分支的稳定引用读回关键材料。若有仅存于该分支的材料，先保全并核实可读，再清理分支。

删除前核对远端、默认分支、保护规则和预期提交，按 [qatlib-forge 的分支删除说明](https://quantum-atlas-ai.github.io/qatlib-tools/docs/forge#concurrent-writes)执行并读回。远端提交有变化时重新核对。自然收口按[临时收口约定](#natural-closeout)保存现场。

<a id="research-contributions"></a>
## 研究贡献 PR 的通用规范

人类、任意 harness 或自有 skill 均可贡献；四字段（`问题`、`贡献范围`、`材料与验证`、`评价入口`）与登记检查见 **[CONTRIBUTING.md](CONTRIBUTING.md#research-contributions)**。

<a id="repository-ecosystem"></a>
## 四仓职责

通用成果沿 `qatlib-dev → qatlib-staging → qatlib`（GitHub 公开库）发布，OQ 专注研究并交回成果。

| 仓库 | 职责 |
| --- | --- |
| [qatlib](https://github.com/quantum-atlas-ai/qatlib)（GitHub 公开库） | 对外 Lean 库 `Qatlib`；干净新根，线性历史。 |
| [qatlib-staging](https://github.com/quantum-atlas-ai/qatlib-staging)（Staging） | 发布前验证与缓存；`qatlib-dev` 治理，OQ 无发版权。 |
| [qatlib-dev](https://github.com/quantum-atlas-ai/qatlib-dev)（Dev） | 通用库主仓；GitHub 权威，Gitea 只读。 |
| [qatlas-open-question](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question)（OQ，本仓） | Gitea；问题卡、工作区与四层成果。 |

前三仓以 GitHub 为准，旧冻结库历史存于 `qatlib-staging` 与 `v2.0.4`。本仓锁 `Qatlib@4e8ad0ff0c86d3f869146d488f93ab1a3eec961f`，不依赖 `QatlibDev`；见 [lakefile.toml](lakefile.toml) 与 [lake-manifest.json](lake-manifest.json)，升级须核锁与消费者。

<a id="promotion-release-cycle"></a>
### OQ 升锁

上游发布由 `qatlib-dev` 组织，OQ 无写入、合并或发版权。`qatlib-staging` 快照仅预演，非正式锁；发布至 GitHub 公开库 `qatlib` 须当轮授权并用 [qatlib-release](https://github.com/quantum-atlas-ai/qatlib-dev/blob/main/.agents/skills/qatlib-release/SKILL.md)（非全局 `qatlas-release`），其 SHA 不同于 staging。待该公开库 CI 通过且 R2 清单 HTTP 200 后，OQ 才改 `rev`、运行 `qatlib-env run --no-prepare -- lake update Qatlib` 并验证消费者（Dev 合入不代替）。见 [Dev 规则](https://github.com/quantum-atlas-ai/qatlib-dev/blob/main/AGENTS.md)与[晋升技能](skills/qatlas-promote-to-dev/SKILL.md#upstream-release)。

## 工具与技能路由

工具见 [scripts](scripts/README.md) 与 [Python](python/README.md)；`qatlib_forge` 从环境、`gt`/`tea`、本地配置或 git credential 取认证，不索要或打印 token。先推分支再经 `qatlib-oq pr`（通用托管用 `qatlib-forge`）传正文文件并读回；Dev PR 投向 `quantum-atlas-ai/qatlib-dev`。

- [qatlas-hello-open-question](skills/qatlas-hello-open-question/SKILL.md)：导览与环境准备（含 Windows）。
- [qatlas-pursue](skills/qatlas-pursue/SKILL.md)：贡献登记与自主研究，按任务选择入口。
- [qatlas-overview](skills/qatlas-overview/SKILL.md)：只读检索成果与缺口。
- [qatlas-frame](skills/qatlas-frame/SKILL.md)：立题/重定题卡，不启动研究；见[确认](skills/README.md#problem-framing)。
- [qatlas-research](skills/qatlas-research/SKILL.md)：数学推导与实验。
- [qatlas-formalize](skills/qatlas-formalize/SKILL.md)：Lean 证明与消费者。
- [qatlas-assess](skills/qatlas-assess/SKILL.md)：独立评价与 `A`。
- [qatlas-consolidate](skills/qatlas-consolidate/SKILL.md)：归并至 OQ 四层。
- [qatlas-promote-to-dev](skills/qatlas-promote-to-dev/SKILL.md)：前三层交 Dev 与清理。
- [qatlas-manuscript](skills/qatlas-manuscript/SKILL.md)：唯一撰稿入口。

具名 skill 可选，不强制固定稿件或每轮同步 Lean；选用留 `.agents/skills`，同主线切 `research`/`formalize` 不另开 PR。无参数 `pursue` 只选已开展研究；未启动题首次须人类或强模型指引，手动指定除外。见[研究范围](skills/README.md#research-evolution)。

<a id="collaboration"></a><a id="roles"></a><a id="states"></a><a id="round-handoff"></a>
## 研究推进

<a id="gitea-wip-ready"></a>
Gitea 以 `WIP: ` 标 Draft，去前缀即 Ready；与正文状态（`working`/`review-ready`/`absorb-ready`）独立，不代表验收或合并授权（见[状态](skills/README.md#states)与[PR 工具](scripts/README.md#pr-operations)）。

完整交审与阶段交回见[状态约定](skills/README.md#states)及[吸收与交回](skills/README.md#absorption-policy)。

<a id="library-ownership"></a>
### Lib 与 OQ 的分工

Dev 管 `metadata/` 与接收，OQ 管选题、题卡、pursuit 与流程；两仓文档结构不必相同。身份见[pursuit](pursuits/README.md#primary-research-unit)，题卡见[格式](questions/README.md#card-conventions)与[命名](questions/README.md#unit-naming)。

OQ 四层存采用结果与待晋升闭包：`consolidate` 归并，`promote-to-dev` 交前三层，整题 `A` 非晋升门槛，不另写提案层。`qatlib-tools` 锁于 [pyproject.toml](python/pyproject.toml)，只分发 `qatlib-oq` 调用公共包，不借道 Dev 或复制核心。上游修补向归属仓提 PR，不在 `docs/` 留补丁，交付后升 pin；无改动不建空 PR。

<a id="cross-repo-boundary"></a>
### 跨仓写入边界

**OQ 视角 Agent 均不得合并 Dev PR（含流程 PR）。** 代码归属不授予跨仓写权；不得改 `qatlib-dev`、GitHub 公开库 `qatlib`、论文仓或依赖目录冒充交付，不推 `pursue/*` 至其他仓。检索区分已锁接口与 Dev 候选；旧 GOALS 只留历史。

投向 `qatlib-dev` 或 GitHub `qatlib` 的 PR 留[`[open-question]` 标记](skills/README.md#open-question-origin)与实际改动类别（不增写权）；流程/工具确有配套时上游 Ready、OQ Draft，合入后再适配。**未经用户明确允许，不得切换上游 PR 的 Draft/Ready**，修复用提交、评论或正文。消费上游接口或清理副本须等 GitHub `qatlib` 发布、R2 与精确升锁到位（此前保留副本与 Draft，无依赖归并不空等），就绪后切换消费者并用 `trash-put` 回收。见[跨仓协作](skills/README.md#cross-repository)。

<a id="absorption-policy"></a>
### 吸收与交回

职责与停续见[吸收与交回](skills/README.md#absorption-policy)，由[交接参考](skills/qatlas-pursue/references/workspace-and-pr.md#handoff-marker)落实，不另立停线规则；仅改源 PR 交接段并保留他人内容，`absorb-ready` 非验收或 Ready。

<a id="first-checkout-and-build"></a><a id="automatic-ci"></a>
## 数学严谨与工程门禁

正式数学与代码按[准入规范](QatlibOpenQuestions/README.md)及[交付检查](CONTRIBUTING.md#delivery-and-checks)维护。

**本地 Lean/Lake 必须经 `qatlib-env` 共享池执行，严禁绕过监督器、限额或改写工具链。** 超预算重任务仅当次已授权可用 `--allow-local-heavy`（仍受 cgroup 限额），或交远端并记录待核范围。核对查 `qatlib-env config explain`、`pool status` 与 `docs`。

本仓脚本、门禁与 CI 的适用范围见[验证说明](scripts/README.md#validation)。

<a id="research-publication"></a>
## 研究稿与论文

研究材料见[工作区说明](pursuits/README.md#materials)。专题手稿在归属工作区的 `pursuits/<slug>/manuscript/` 内维护，根目录 [`manuscripts/sources.json`](manuscripts/sources.json) 只作顶层登记清单。授权、来源、撰写及交付按[成文细则](docs/research-to-manuscript.md)执行。

<a id="natural-closeout"></a>
## 自然收口

按[临时收口参考](skills/README.md#temporary-closeout)保存、验证、读回并暂停本轮。

<a id="deferred-work"></a>
## 待办与延后实现

扩展流程或工具前先读对应 README“待办与延后实现”；见[技能待办](skills/README.md#deferred-implementation)与[角色](skills/README.md#roles)。
