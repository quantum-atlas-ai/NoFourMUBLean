## 3. 社区讨论索引（仅记录当时读取内容与范围）

| 链接 | 当时读取的具体内容 |
|---|---|
| [google-deepmind/formal-conjectures #6918](https://github.com/google-deepmind/formal-conjectures/issues/6918) | 2026-10-07 创建，读取时 open、无评论。提议在计算辅助证明被认为可接受时，将维数六答案改为 3、标记 solved；正文同时注明发布的 Lean 只有 ≤5，且 AI 辅助比较可能有误。提案和 `solution found` 标签不是独立复跑认证。 |
| [formal-conjectures PR #6898](https://github.com/google-deepmind/formal-conjectures/pull/6898) | 读取时 open、未合并。新增 `upper_five` 变体与 OpenAI 原证明链接，而完整维数六最大数量仍保留 `research open`。 |
| [上述 PR 的实际 OpenQuantumProblems/13.lean](https://github.com/google-deepmind/formal-conjectures/blob/95c19dc6fb034611039de84f607ee1932d82b867/FormalConjectures/OpenQuantumProblems/13.lean) | 读取了具体声明，不只是依据 PR 标题推断：`mutuallyUnbiasedBases_dim6_bounds.variants.upper_five` 是 ≤5，完整问题另列。 |
| [PR #6898 审阅 5441067617](https://github.com/google-deepmind/formal-conjectures/pull/6898#pullrequestreview-5441067617) | 明确区分源码／公理配置检查和实际 `#print axioms`／Comparator 执行。审阅者实编的是另一个 circulant Hadamard 结果，不是 MUB 全证明；其余比较是源码级审阅。 |
| [PR #6898 回复 6045088846](https://github.com/google-deepmind/formal-conjectures/pull/6898#issuecomment-6045088846) | 作者据审阅意见进一步区分哪些检查执行过、哪些没有执行。 |
| [vx-lang/Vx #1489](https://github.com/vx-lang/Vx/issues/1489) | 2026-10-10 的独立计算复跑跟踪；明确报告维数六 MUB 所引 `verification/code/` 不在仓库。因此这是另一份相同交付缺口的具体记录，不是 MUB 数学结论错误的证明。 |
| [OpenAI 初始提交评论 203824333](https://github.com/openai/math/commit/adc7f1241b42e322a6451854ab7e4b4c146bf78a#commitcomment-203824333) | 社区贡献者提供目录路径检查与中文阅读／验证指南，明确说是结构检查而非数学验证，并询问 Issues/Discussions 关闭时的反馈渠道。 |
| [该社区贡献索引](https://github.com/zoahdev/math/blob/docs/chinese-reading-guide/COMMUNITY_CONTRIBUTIONS.md) | 上条评论给出的资料入口；本聊天只将其作为索引线索，不记为独立 MUB 证明认证。 |
| [openai/math PR #1 讨论](https://github.com/openai/math/pull/1) | 阅读了发布更新评论；包含一般评价和外部新闻链接，没有由这些评论取得全局 MUB 原执行包或 MUB 专项独立认证。 |

<details>
<summary>本聊天检索过程中遇到的延伸入口（与本题专项认证分开）</summary>

- [PR #6898 评论 6054917390](https://github.com/google-deepmind/formal-conjectures/pull/6898#issuecomment-6054917390)：其他 Erdős 问题的登记对应讨论，非 MUB 专项结果。
- [PR #6898 评论 6074373344](https://github.com/google-deepmind/formal-conjectures/pull/6898#issuecomment-6074373344) 链接 [Erdős Problems 论坛 blog:10](https://www.erdosproblems.com/forum/thread/blog:10)。保留为当时遇到的外部线索，不作为已审查的 MUB 复现证据。
- [OpenAI PR #1 评论 6094466424](https://github.com/openai/math/pull/1#issuecomment-6094466424) 链接 [2026-10-08 CNBC 访谈](https://www.cnbc.com/video/2026/10/08/nyus-tristan-buckmaster-on-the-controversy-over-openais-math-findings.html)。本聊天未对访谈正文作 MUB 专项核验。
- [gecrooks/mub6](https://github.com/gecrooks/mub6)：实际查阅了 README，是另一项 Karlsson 家族／认证排除项目；README 自己区分实验等级与尚未完成的目标，不是 OpenAI 全局执行包的镜像，也不是本聊天重跑成功的项目。

本聊天还核查了 `openai/math` 的仓库入口：当时 Issues 和 Discussions 均关闭、外部 PR 受限制，故主要专项讨论位于其他仓库。没有把“未检索到更多讨论”写成“社区没有讨论”，也没有把这些提案、评论、标签当成全社区共识。

</details>
