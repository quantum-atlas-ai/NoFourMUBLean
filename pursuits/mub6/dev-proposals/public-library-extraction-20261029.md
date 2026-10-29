# mub6：公共库提取提案

固定 OQ 源：[# 106](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/106) @ `9c8678c3cf09e9ebf8ae8838c5740414e451d74c`；目标 Dev 基线 `7e9451bd2468fb83ea1d015ccb4602ac542a0663`，Frozen pin `14fce0be5c51f492786c9d881ed231bee62d9384`。

## 实际差额与拟议归属

候选有限图覆盖和可信球排除检查器的通用有限几何层。通用对象/证明进入 Dev Foundations；逐篇原文 claim 对应进入 Papers；原题终点、研究稿与诊断仍由 OQ 持有。此处是候选提案，只有首批实际移植并验证的文件可计为本次代码交付。

## 来源入口

- `QuantumAlgorithmOpenQuestion.lean`
- `QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6.lean`
- `QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/MUB6ExclusionCoverageBridge.lean`
- `QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SignedSeedCenterFourier.lean`
- `QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/SignedSeedGridFreeFullMatrix.lean`
- `QuantumAlgorithmOpenQuestion/OpenQuestions/MUB6/StageAConcreteJacobian.lean`
- `verification/QatlasOpenQuestionTests.lean`
- `verification/QatlasOpenQuestionTests/MUB6ExclusionCoverageBridgeRegression.lean`

## 前提与消费者

signed-seed 局部区域、半径及给定覆盖前提不得删；不是全域 MUB 排除。迁移保留所有输入、量词、零端点、归一化、查询/门/位费的原类型；公开 FQN 需要兼容导出，不能用重新命名破坏源消费者。

先从 StageAConcreteJacobian 分离一般有限矩阵/余项界，核已有库等价；源端六维几何保留 OQ。新的上游代码不得 import QuantumAlgorithmOpenQuestion，Foundations 不得 import Papers；先检索 Dev 与锁定 Frozen 的实际定义，不把未检索到一个名称视为数学缺库。

## 接收条件

精确依赖闭包、原证明归属、严格字面消费者和最终干净提交的完整 check.sh 是代码接收依据。外部论文另核固定版本、许可证/来源、对象桥与 claim 映射。未完成部分在 Draft 中逐项保留，不因目录迁移认证整篇或整题完成。Dev 实际合入后 OQ 才更新 pin/薄适配，不抢改 source 或 Frozen。

## 实际提案落点

[Dev #366（Draft）](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/pulls/366) @ `0cbb1ec6ace6744205a5dfde9e218de1f1e1bfa7`。本题已提交具体分层与依赖提案，本批尚未向 Dev 搬入该题源码；不得由共享接收链接推断已经移植。 此记录不授权合并，也不将未迁移部分登记为 coverage。
