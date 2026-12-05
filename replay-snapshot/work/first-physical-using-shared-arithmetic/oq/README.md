# QuantumAtlas 开放问题研究 (`qatlas-open-question`)

OQ 作为开放问题研究仓，围绕具体问题组织研究。每道题用一张问题卡明确研究对象、数学模型、文献来源和完整目标；展开研究后，在 `pursuits/<slug>/` 研究工作区持续保存推导、实验、形式化和评价材料。

本仓既研究尚未解决的开放问题，也重构重要的已有结果。Dev 侧重按论文和具体结论组织形式化、建设可复用定理库；OQ 侧重一道问题的完整论证、模型之间的衔接和持续研究过程。任务的完整目标及实际推进需要，决定它归属于哪个仓库。

当原开放问题后续被外部解决时，沿用原题卡与 `pursuits/<slug>/` 研究工作区，保留 `kind: open`，使用 `resolved_externally` 记录经核准的固定来源，并用 `status` 单独记录本仓重构进度。立题时即为重构已知结果的卡使用 `kind: reconstruction`。只有研究命题发生实质变化，例如加强原题的指数，才另立新卡并用 `followup_to` 指回原题。Site 将重构平实归类；只有未登记外部解决、完成本仓目标且有适用独立 A 评价的开放问题，才进入原创突破成果统计。字段缺省本身不证明全网仍未解决。

- **开放问题研究面板**：<https://pursuit.qatlas.chenzhaoyun.com/>
- **Gitea 组织主页**：<https://git.chenzhaoyun.com/qatlas-lean-org>

---

## 快速上手

### 1. 一段 Prompt 全自动接入（推荐）

打开你常用的 AI Agent（如 Claude Code、Cursor、Antigravity 等），直接发送以下 Prompt。Agent 会自动为你安装 Gitea CLI（`gt`）、引导登录并挂载 Git 凭据助手、克隆本仓库，随后启动仓内的 [`qatlas-hello-open-question`](skills/qatlas-hello-open-question/SKILL.md) 交互式向导：

```text
请帮我接入 QuantumAtlas 开放问题研究系统：
1. 参考 https://gitea.com/gitea/cli/releases 安装 Gitea CLI（gt），引导我登录 https://git.chenzhaoyun.com，并执行 gt auth setup-git --host https://git.chenzhaoyun.com 配置 Git 凭据助手；
2. 与我确认本地存放目录后，克隆 https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question.git 并进入该仓库。按 https://quantum-atlas-ai.github.io/qatlib-tools/ 的安装手册准备环境；
3. 执行仓内的 qatlas-hello-open-question 技能，引导我配置环境并开始探索或提出开放问题。
```

### 2. 手动命令行克隆与初始化（可选）

如果你倾向于手动执行终端命令：

```bash
# 1. 参考 https://gitea.com/gitea/cli/releases 安装 gt 后，交互式登录并挂载 Git 凭据助手
gt auth login --host https://git.chenzhaoyun.com
gt auth setup-git --host https://git.chenzhaoyun.com

# 2. 克隆本仓库并进入工作目录
git clone https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question.git
cd qatlas-open-question
```

Windows 安装和长路径检出见 [Qatlib Tools 双语手册](https://quantum-atlas-ai.github.io/qatlib-tools/)。

进入仓库后，直接对 Agent 说「**帮我快速上手这个仓库**」（触发 [`qatlas-hello-open-question`](skills/qatlas-hello-open-question/SKILL.md)）：
- **仅浏览现状或提出新开放问题**：无需下载本地 Lean 编译缓存，立即可用；
- **需要在本机编译验证 Lean 4 证明**：向导会协助检查 `elan` 并在隔离环境安装 `qatlib-oq` 及固定的公共工具，再在后台执行 `qatlib-oq lint --prepare-only`，物化精确锁定依赖并恢复可用的 Cloudflare R2 预编译缓存。文献和理论分析本身无需安装 Lean。

只浏览题卡、查阅文献或参与理论分析时，无需安装 Lean。仅安装当前 Lean 工具链本体约占 **3 GiB**；带 Mathlib 的小项目可按约 **10–15 GiB 空闲磁盘**准备。对本仓单个工作树，恢复所需预编译缓存、及时回收闲置的 `*.setup.json`，且只验证当前目标时，建议预留约 **25–40 GiB 空闲磁盘**、**8–16 GiB 内存**，16 GiB 更稳妥。8–16 GiB 是日常单目标、低并发增量工作的经验建议，并非本轮严格测定的内存下限。实测一个已有工作树及依赖的构建材料约 47.94 GiB，其中 `setup.json` 路径清单占 32.36 GiB；另一同锁工作树按完整库和测试清单补算共享构件、扣除 setup 并按 inode 去重，再加工具链与源码后，已有材料约 **21.09 GiB**，下载暂存和版本增长另留余量。历史共享池不能完整叠加到每个工作树，相同 inode 也只应计一次；建议的适用条件见[分场景预算与实测边界](skills/qatlas-hello-open-question/references/resource-requirements.md#recommendations)。

巨大数值证书和多路冷编译另作预算，已有 OQ 重模块内存记录见[资源实测](skills/qatlas-hello-open-question/references/resource-requirements.md#memory-evidence)。通用资源池、缓存与 `module` 导入规则统一查阅 `qatlib-env docs`，即工具仓唯一根 README 的离线副本；本仓仅保留 OQ 资源证据、研究规则与项目门禁。清理旧研究环境前，先按[安全流程](skills/qatlas-hello-open-question/references/legacy-cleanup.md)保全成果并核准范围。

---

## 仓库规则与个人本地偏好

长期原则见 [ADR](docs/adr/README.md)，共享术语见 [GLOSSARY.md](GLOSSARY.md)，本地偏好的读取顺序和适用范围见 [Agent 指令](AGENTS.md#agents-local)。

---

## 仓库目录结构与导航

| 目录 / 文件 | 用途与说明 |
| --- | --- |
| [`questions/`](questions/README.md) | **开放问题目录**：按自然名保存问题卡，记录提出背景、精确数学命题、文献来源及关联工作区 |
| [`pursuits/`](pursuits/README.md) | **研究工作区**：按 `pursuits/<slug>/` 组织各题的数学推导、路线摘要、计算实验程序、获授权论文手稿 `manuscript/` 与[当前总体评价表](pursuits/README.md#review-dashboard) |
| [`manuscripts/sources.json`](manuscripts/sources.json) | **论文手稿登记**：正文、图表与编译入口在各工作区 `pursuits/<slug>/manuscript/`；本文件只登记入口与来源，说明见 [`manuscripts/README.md`](manuscripts/README.md) |
| [`QatlibOpenQuestions/`](QatlibOpenQuestions/README.md) | **正式 Lean 4 定理库**：存放公开定义、经机器验证的定理及严格消费者测试 |
| [`python/`](python/README.md) | **OQ 单一 Python 包**：`qatlib-oq` 维护本仓题卡、贡献格式与项目门禁，单向调用固定版本的公共 `qatlib-tools` |
| [`skills/`](skills/README.md) | **研究流程与角色技能**：面向 AI Agent 的全流程技能定义（导览、立题、探索、评估、归并、成文） |
| [`scripts/`](scripts/README.md) | **工具与脚本参考**：环境初始化、跨库统一检索、PR 读写与本地门禁脚本说明 |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | **贡献指南与 PR 规范**：[通用研究贡献规范](CONTRIBUTING.md#research-contributions)、PR 类别与本地验证门禁 |
| [`AGENTS.md`](AGENTS.md) | **Agent 执行入口**、本地偏好与跨仓维护分工 |

---

## 核心工作流与常用技能

你可以在当前 Agent 会话中直接通过自然语言或技能名开展以下操作：

| 使用场景 | 对应技能与入口 | 说明 |
| --- | --- | --- |
| 初次上手导览与后台环境准备 | [`qatlas-hello-open-question`](skills/qatlas-hello-open-question/SKILL.md) | 快速说明仓库结构、确认 `gt` 认证、按需在后台启动 `qatlib-oq lint --prepare-only` 并引导下一步操作 |
| 查看各方向开放问题与研究现状 | [`qatlas-overview`](skills/qatlas-overview/SKILL.md) ｜ [研究现状入口](docs/research-overview.md#entrypoints) | 按领域、主题或关键词只读检索已有问题、进展、评级与理论缺口（也可直接访问[网页面板](https://pursuit.qatlas.chenzhaoyun.com/)） |
| 提出或重新界定开放问题 | [`qatlas-frame`](skills/qatlas-frame/SKILL.md) | 将新想法、猜想或文献后续方向整理为标准问题卡，核查前作背景并提交 `[frame]` PR |
| 研究推进与贡献登记 | [`qatlas-pursue`](skills/qatlas-pursue/SKILL.md) | 围绕选定题目交错推进数学推导（[`qatlas-research`](skills/qatlas-research/SKILL.md)）与 Lean 4 证明（[`qatlas-formalize`](skills/qatlas-formalize/SKILL.md)） |
| 独立科学评估与评级 | [`qatlas-assess`](skills/qatlas-assess/SKILL.md) | 独立核验研究进展、证明完整度与形式化忠实度，给出 `A` / `B` / `C` 评级与四维子评分 |
| 阶段或完整成果归并 | [`qatlas-consolidate`](skills/qatlas-consolidate/SKILL.md) | 将获授权成果归并至 OQ 四层，验证消费者并保留来源、证据与残余 |
| 可复用闭包晋升 | [`qatlas-promote-to-dev`](skills/qatlas-promote-to-dev/SKILL.md) | 将前三层整文件闭包交 Dev，保留本地副本至 Public 升锁，并独立跟进消费者切换与清理 |
| 论文组织与起草 | [`qatlas-manuscript`](skills/qatlas-manuscript/SKILL.md) ｜ [成文流程说明](docs/research-to-manuscript.md) | 基于已固定研究来源单向组织论文结构、LaTeX 正文与图表，并衔接按需语言服务 |

要把成果采用到本仓，从 [consolidate](skills/qatlas-consolidate/SKILL.md) 开始。要把可复用的整文件闭包交给 Dev，从 [promote-to-dev](skills/qatlas-promote-to-dev/SKILL.md) 开始。Dev 接收后先保留 OQ 副本，等公开库发布、R2 工件就绪并完成本仓升锁和消费者验证后，再清理副本。

---

## 本地验证与工程门禁

本仓固定使用 `leanprover/lean4:v4.35.0` 工具链、`autoImplicit = false`、将编译警告视为错误的严格 `Tests`，以及公理白名单 `{propext, Classical.choice, Quot.sound}`（零 `sorry`、零自定义公理）。[环境说明](scripts/README.md#build)记录固定工具安装、依赖物化、缓存和验证步骤。

Gitea 登录和 Git 凭据助手用于克隆、推送本仓和查询 Gitea PR。固定的 `qatlib-tools` 和 Lean 包均从公开 GitHub 拉取。旧 Gitea `qatlib-tools` 镜像已归档。

先按 [Python 工具安装说明](python/README.md#install)安装并进入隔离环境。

```bash
# 仅修改文档、问题卡或脚本工具时：运行静态检查与离线单元测试（无需下载 Lean 缓存）
python3 -B -m qatlib_oq.ci_static
PYTHONPATH="$PWD/python" python3 -B -m unittest discover -s python/tests -p 'test_*.py'

# 修改 Lean 源码、依赖版本或数学合同时：先恢复缓存、验证受影响模块
qatlib-oq lint --prepare-only
qatlib-env run --no-prepare -- lake build <Mod>
qatlib-oq lint
# 最终确切组合交 Build 工作流运行 qatlib-oq lint --build
```

所有本地 Lake/Lean 操作必须经 `qatlib-env` 启动；通用机制见 `qatlib-env docs`。OQ 的重证书准入与检查范围见 [Agent 约定](AGENTS.md#first-checkout-and-build)，安装和项目适配见 [Python 工具说明](python/README.md)；OQ 根包写缓存只使用专属 `LAKE_OPEN_QUESTION_CACHE_KEY`。

更多关于研究贡献 PR 规范及跨仓协作边界，请查阅 [`CONTRIBUTING.md`](CONTRIBUTING.md) 与 [`AGENTS.md`](AGENTS.md)。

<a id="github-acceleration"></a>

### GitHub 受限网络安装

OQ 安装入口默认从官方 GitHub 拉取锁定的 `qatlib-tools`。在已激活的虚拟环境中，可为这次安装指定镜像。

```bash
python python/install_tools.py --gh-proxy https://ghfast.top/
```

Gitea CI 可设置仓库变量 `QATLIB_OQ_TOOLS_GH_PROXY`，未设或留空时直连。镜像只作用于此次安装的 Tools Git 下载。后续 Lean 依赖、工具链和缓存的配置见 [Qatlib Tools 双语安装手册](https://quantum-atlas-ai.github.io/qatlib-tools/)。
