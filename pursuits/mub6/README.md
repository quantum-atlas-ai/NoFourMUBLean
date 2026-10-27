# MUB6：原始四基问题与证明缺口

主研究 unit：`S4-OPEN-MUB6`。表示、局部排除和证书 unit 是本题支撑，保留原依赖与各自验收，不据此合成主问题已完成。

正式目标：[Dev S4-OPEN-MUB6](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/units/S4-OPEN-MUB6.json)。
支撑 units：保留上方表示、局部排除与证书的原限定；具体转换和条件性用途见[唯一详细状态](proof-plan.md)及[正式 API](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/README.md)，本入口尚未逐项指认这些支撑的 unit ID，不从规划图补造已消费清单。

## 当前研究

见[当前数学快照](proof-plan.md)、[seed/Stage A 路线](routes/openai-stage-a.md)和[路线限制](routes/limitations.md)。

## 材料入口

[原合同](card.md) · [seed 合同](contracts/pr631.md) · [正式 API](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/README.md) · [来源](sources/README.md) · [历史附件](attachments/README.md) · [吸收清单](absorption.md)。

- 问题身份与父 unit：`S4-OPEN-MUB6`；稳定问题名称为 `mub6`。
- 题目卡：[六维复空间 MUB](../../questions/mub6.md)。
- **唯一详细当前数学快照**：[proof-plan](proof-plan.md)，按 [GOALS unit 图](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/GOALS/GOALS.yaml) 组织已证转换、条件性接口和残余。
- 冻结合同：[603 合同与编号说明](card.md)、[631 seed/Stage A 合同](contracts/pr631.md)。`603:Gn` 与 `631:Gn` 是不同编号域，不改公开 FQN 或原终点。
- 主路线：[OpenAI seed/Stage A 几何](routes/openai-stage-a.md)；路线限制及有据停止条件：[limitations](routes/limitations.md)。
- 问题专属 Lean：[MUB6](../../QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/README.md)，公共入口为 `QuantumAlgorithm.OpenQuestions.MUB6`。
- 已有下界与固定 T0 排除：[McNulty–Weigert 2012](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib-frozen/src/branch/main/QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/README.md)。
- 来源：[sources](sources/README.md)；历史科学材料：[attachments](attachments/README.md)；原全局执行格式检查：[audit](audit/README.md)。
- 与 MUB 无关的 C02 草稿：[QSP Newton 初步材料](../qsp-newton/README.md)，不计入 MUB 成果。

原题仍是任意四组六维复正交归一基的全部六对无偏约束。已有精确三基、无损132坐标归约、固定实例局部排除、可靠条件性覆盖检查器，以及实际完整基去相位、seed 提取、U(2) 单元/Taylor、框架/极分解与 comparison 几何。**没有任意四基不存在性的无条件定理，没有已接受的全域证书，也没有独立认证 OpenAI 原全局计算。**

已有成果按 [吸收清单](absorption.md) 整理，沿现行 `qatlas-absorb` 流程验收；源码保存、吸收准备、正式合入与原题完成是不同事实。当前组合归 [PR #603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)；[PR #631](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631) 的原提交祖先、讨论、合同与来源证据保留，其关闭不等于独立合入 main。各 PR 评论保存原验证与修正，当前组合不能继承旧结果。是否 `absorb-ready` 及是否合并只以当前版本真实门禁和 PR 状态为准。

未完成的 [全矩阵半径推导](routes/grid-free-full-matrix-draft.md) 与 [历史复现材料：精确有限检查](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/experiments/no-grid-exact-checks.py) 作为可恢复材料保留，不作已证输入；正式已证上界仍是 G34 的局部下块 `<1/4`。

本包保留任务卡、逐 G 合同和自然语言路线，但不是运行状态数据库。实际 head、代理、命令、退出码及受测版本只放 PR；论文身份与实际 coverage 以 metadata 为权威。三篇论文虽按用户限定的例外以真实来源和 `qatlas_id_pending` 暂时登记，
仍缺注册表签发的真实统一身份，不造 `qa_`；此债务与已验收局部成果
明确保留，父 unit 只可部分验收，不能以辅助成果宣称完整目标完成。源码归属与验收遵守 [OpenQuestions](../../QuantumAlgorithmOpenQuestion/OpenQuestions/README.md) 和 [唯一验证手册](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md#local)。


<a id="frontier-review-20261017"></a>
## 2026-10-17 调研与评价

固定main `52a25038c05b5e6de248ae31eaddb7bb8dd0d36a`；终点评级 **父unassessed；各子unit依GOALS**。已有完整解决主张应降低首次突破预算；缺公开执行材料不证明该主张错误。仅建议真实comparison/Jacobian/可靠余项→一枚正宽度接受单元，检查有效性再扩大覆盖；固定T0、Sun48域及条件StageC不等于所有合法源的全域证书。

本节是[当时全局评价](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#review-dashboard)的单题反馈，依赖关系见[当时的unit依赖表](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/6afdcd2bff2ce7c039b1d3623665a26f0f36114d/OPEN-QUESTIONS/research-history.md#review-unit-dependencies)；两者均为历史记录，不代表当前评价。复用原包现状和固定来源，不宣称本轮重验全部证明；未修改原合同、验收或任务状态，不启动新pursue。
