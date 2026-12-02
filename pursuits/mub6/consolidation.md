# MUB6 阶段归并

## 采用范围

- 来源为 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 的固定 head `76ffd0d27f950335547f86872bbec1519ba8a6a8`。完整原始 Lean 发布物、原始证书输入和已实际运行的最大元消费者保存在[原件目录](sources/no-four-mubs/README.md)。
- OQ 的 [完整基最大元等价](../../QatlibOpenQuestions/OpenQuestions/MUB6/CompleteAtlasMaximum.lean)把原题的最大元与四组酉矩阵不存在精确等同，并复用显式三基下界。旧 OpenAI 路线的 [九坐标盒覆盖判据](../../QatlibOpenQuestions/Papers/MUB6SeedRerun26/BoxDistance.lean)来自 MIT 发布的独立重跑；已抽取为公开依赖闭包。
- 原版全域消费者和空 record 最大元消费者分别用官方 `leanchecker --fresh` 重放，均退出 0，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。[全域回执](sources/no-four-mubs/native-global-verification.json) · [最大元回执](sources/no-four-mubs/native-recordfree-fresh-retry-verification.json)
- 源档的两个工具链入口均经过解包检查。原锁的完整基模型源文件与已实际验证的输入逐字节一致。

## 残余与恢复入口

- 显式三基给出下界。全域上界仍需给出全部真实种子与边界球的覆盖、转移、Fourier 锚点，以及独立 Tao 排除。各路线所依赖的原始输入、局部核验和迁移诊断继续从 [#1766 固定数学快照](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/76ffd0d27f950335547f86872bbec1519ba8a6a8/pursuits/mub6/proof-plan.md)恢复。
- 独立复评 [#1798](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1798)针对 [#1787](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1787) 的首个种子椭球，建议先在 Lean 4.35 上把真实的两个侧签名和相位预算用作同一个包络实例，再接同球的 Stage C。要扩大采用范围，应先完成这一实例或者其等价接口的核验。

九维种子盒的接收入口为 [Dev #1660](https://github.com/quantum-atlas-ai/qatlib-dev/pull/1660)。完整基最大元等价由该题工作区维护，后续全域证书继续从 [#1766](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/pulls/1766) 接续。
