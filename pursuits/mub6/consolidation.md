# mub6：全 PR consolidate 接收记录


## 2026-11-01 实际接收更新

Dev #366 已于 2026-10-31 22:37:14（北京时间）由维护者合并，源提交 `8be0a75580af803fc60916af1875142254ba9cb9`，merge SHA `5c4348733178b51d7cbeae5c897150a9023bc688`。本题已接收的准确范围与未完成义务见[当前五列表](../../docs/consolidations/2026-10-29-all-pr/pr124-question-tables.md)，实际合并后核查见[新回执](../../docs/consolidations/2026-10-29-all-pr/validation-postmerge-20261101.json)。下方早期批次的 Draft、待合并、旧路径与局部验证说明仅保留历史身份，不覆盖本段新事实。

用户于 2026-11-01 明确授权按 #366 已合并范围对 #122 进行阶段归并。当前操作状态为 working（按用户授权准备阶段归并），本阶段的已接收范围与验证结果见上述回执；所有原未完成义务继续保留，不改列为已完成或 OQ-only，也不自动启动后续研究或关闭来源 PR。OQ 原锁组合与新 Dev 的外部接收目标分开核验，不宣称已完成整仓 v2 迁移。


## 固定来源与当前判断

来源：[# 106](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/106)。本轮主源 `9c8678c3cf09e9ebf8ae8838c5740414e451d74c`，OQ 基线 `9d2569c4df7258d05c6b4a385d2cbe6ba5088b72`，Dev 基线 `7e9451bd2468fb83ea1d015ccb4602ac542a0663`。来源作者、原合同、历史验证和有效失败路线继续保留；本记录只覆盖所列版本。新增源提交另列，不自动吸入。

本线纳入全 PR 接收清点与候选提取；当前为 Draft，尚未完成源树合并、最终组合验证或 Dev 接受。源 PR 的工作状态与本接收阶段不同，控制字段以实际远端读回为准。

## 分层与提案

可提取内容：候选有限图覆盖和可信球排除检查器的通用有限几何层。

准确边界：signed-seed 局部区域、半径及给定覆盖前提不得删；不是全域 MUB 排除。

具体接收动作：先从 StageAConcreteJacobian 分离一般有限矩阵/余项界，核已有库等价；源端六维几何保留 OQ。

[Dev 提案与接口边界](dev-proposals/public-library-extraction-20261029.md)与本记录一起提交；不只放在 PR 评论或聊天里。

## 验证与剩余

已核固定源、变更清单与讨论快照；候选识别不等于逐行数学认证。当前没有把源作者完整门禁转授给本次 Dev 组合。最终实际 Dev 提交、完整门禁、下游适配和链接由后续接收回执补齐；不预填 acceptance、gset_review、评级或论文覆盖。

本轮不关闭原研究 PR、不自动切换 Ready、不删除既有未完成材料。后续投入须依据 #118 评价、具体未闭桥与用户授权；仅存在 residual 不自动开启新 pursue。

## 实际 Dev 接收入口

[Dev #366（Draft）](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/pulls/366)，固定提交 `0cbb1ec6ace6744205a5dfde9e218de1f1e1bfa7`。本题已提交具体分层与依赖提案，本批尚未向 Dev 搬入该题源码；不得由共享接收链接推断已经移植。 原 FQN 与源工作树保留；没有上游合入或 OQ pin 适配声明。
