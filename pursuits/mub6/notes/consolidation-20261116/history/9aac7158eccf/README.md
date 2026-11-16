# MUB6：原始四基问题与证明缺口

- 问题身份与父 unit：`S4-OPEN-MUB6`；稳定问题名称为 `mub6`。
- 题目卡：[六维复空间 MUB](../../docs/open-questions/S4-OPEN-MUB6.md)。
- **唯一详细当前数学快照**：[proof-plan](proof-plan.md)，按 [GOALS unit 图](../../GOALS/GOALS.yaml) 组织已证转换、条件性接口和残余。
- 冻结合同：[603 合同与编号说明](card.md)、[631 seed/Stage A 合同](contracts/pr631.md)。`603:Gn` 与 `631:Gn` 是不同编号域，不改公开 FQN 或原终点。
- 主路线：[OpenAI seed/Stage A 几何](routes/openai-stage-a.md)；路线限制及有据停止条件：[limitations](routes/limitations.md)。
- 问题专属 Lean：[MUB6](../../QuantumAlgorithm/OpenQuestions/MUB6/README.md)，公共入口为 `QuantumAlgorithm.OpenQuestions.MUB6`。
- 已有下界与固定 T0 排除：[McNulty–Weigert 2012](../../QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)。
- 来源：[sources](sources/README.md)；历史科学材料：[attachments](attachments/README.md)；原全局执行格式检查：[audit](audit/README.md)。
- 与 MUB 无关的 C02 草稿：[QSP Newton 初步材料](../qsp-newton/README.md)，不计入 MUB 成果。

原题仍是任意四组六维复正交归一基的全部六对无偏约束。已有精确三基、无损132坐标归约、固定实例局部排除、可靠条件性覆盖检查器，以及实际完整基去相位、seed 提取、U(2) 单元/Taylor、框架/极分解与 comparison 几何。**没有任意四基不存在性的无条件定理，没有已接受的全域证书，也没有独立认证 OpenAI 原全局计算。**

研究继续，暂不 `pursue-absorb`、不转 Ready、不合入 main。当前组合和后续研究归 [PR #603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)；[PR #631](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631) 的提交、讨论、合同与来源证据保留，并保持开放 Draft。两个 PR 的评论分别保存各自原验证和修正记录；合入研究分支不继承历史验证结果。

本包保留任务卡、逐 G 合同和自然语言路线，但不是运行状态数据库。实际 head、代理、命令、退出码及受测版本只放 PR；论文身份与实际 coverage 以 metadata 为权威。没有真实统一身份时保留登记缺口，不造 `qa_`，不以辅助成果登记父 unit 完成。源码归属与验收遵守 [OpenQuestions](../../QuantumAlgorithm/OpenQuestions/README.md) 和 [唯一验证手册](../../docs/dev-doc/lean-validation.md#local)。
