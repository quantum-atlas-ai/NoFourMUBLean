任务状态：进行中（working）
<!-- qatlas-task {"state": "working", "head": "ae539b38d693eb57609bf99550bc3078816e5386", "research_scope": {"question": "mub6", "units": ["S4-OPEN-MUB6"], "coverage": "partial", "evidence_kind": "mixed", "contract_commit": "e99eb56dd23cf30a880251f839b6c9df7b3bdb47"}} -->

## MUB6 研究接续

| 字段 | 内容 |
| --- | --- |
| 问题 | [六维复空间中四组 MUB 的存在性与完整排除证书](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ae539b38d693eb57609bf99550bc3078816e5386/questions/mub6.md)，主单元 `S4-OPEN-MUB6`。终点是无需输入证书参数的任意完整复正交基最大数定理。 |
| 贡献范围 | 基线 `e51c097aff9f8287e97c7c317ec77cdb2dac702b`，研究提交 `ae539b38d693eb57609bf99550bc3078816e5386`。保留 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的全部 Git 历史和原合同，在已合入的四项成果上继续首球几何、Tao 例外与全域覆盖。 |
| 材料与验证 | [数学快照](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ae539b38d693eb57609bf99550bc3078816e5386/pursuits/mub6/proof-plan.md#kernel-atlas) · [原始发布物、复核与实际证书参数](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ae539b38d693eb57609bf99550bc3078816e5386/pursuits/mub6/sources/no-four-mubs/README.md) · [首球整数独立复算](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ae539b38d693eb57609bf99550bc3078816e5386/pursuits/mub6/experiments/check_first_cubic_identity.py)。 |
| 评价入口 | 当前完整合同尚待独立评价。先前首球阶段的 [#1798](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1798) 只适用于其记录的被评版本。 |

## 已纳入主线

| PR | 内容 | 独立具名验证 |
| --- | --- | --- |
| [#1933](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1933) | Tao 筛 12 等分层实际物理分类 | [#20230](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/20230) |
| [#1943](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1943) | 2,775 个坐标框架，切向全表整数重算及首十二个种子的内核分片 | [#20247](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/20247) |
| [#1944](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1944) | 四个极端种子的八侧原中心有向根 | [#20266](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/20266) |
| [#1945](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1945) | 首球 256 格的整椭球严格性及符号消费者 | [#20270](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/20270) |

## 本研究分支的进展

首球的 1,920 个实原始系数、1,344 个投影系数、算子范数上界 3、物理候选与同一方向三阶张量的等式，以及扰动后的上界 3143/1000，已用原生 Lean 4.35 具名构建核验。对实际中心行正交、逐项单位模和指定的两侧根管，径向 Taylor 界也已具名核验。独立整数复算通过 256 个方向的 5,376 项比较。研究分支承担的整题为 partial。其余图块、连续配置到阶段 C 标签的覆盖、球间转移及 Tao 更细层仍各有待补实例。

首个完整半径的 21 维法向解支已经闭合。定理 `FirstCubic.released_normal_graph` 从真实的双侧中心根出发，给出原参数闭球上的连续解和内部解析性，法向范数严格小于 7/2500。严格消费者的内核审计只允许三条标准公理。此处的方程是 21 维投影方程，向 30 个物理 Gram 分量、方向签名和发布的逐球 `hC1` 转换仍需后续证明。原 #1766 已作为由本 PR 接续的历史草稿关闭，原分支和完整历史可读。

按用户要求，本分支另以独立提交更新 [qatlas-pursue](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ae539b38d693eb57609bf99550bc3078816e5386/skills/qatlas-pursue/SKILL.md)，同一作者在同题的后续工作默认追加到自己的开放研究 PR。首球与全域后续工作统一在本 PR 接续。
