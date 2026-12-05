# QEC复现使用的概率、测量与通道闭包

本目录保存来自原复现主题的通用闭包，保留`QecReproduction`公开声明名；只依赖Mathlib、锁定公开Qatlib和OQ较低层。完整模块清单与来源见[收编记录](../../../pursuits/qec-reproduction/consolidation.md)。

```lean
import QatlibOpenQuestions.Concepts.QecReproduction.ChannelCPComposition
import QatlibOpenQuestions.Concepts.QecReproduction.MeasurementInstrument
import QatlibOpenQuestions.Concepts.QecReproduction.PauliSymplectic
```

- 有限概率、POVM、projective measurement、ensemble与instrument保留原模型和全部非负性、归一与完备性前提。
- `ChannelCompletelyPositive`、`ChannelChoi`和`ChannelCPComposition`的通道消费者是实`Fin 2` Kraus族和`Fin 4`测试矩阵的PSD、迹与复合性质。它们没有证明一般CP、Choi、Stinespring等价或任意辅助空间/复Hilbert版本。
- Naimark相关模块保留原有限/对角/二阶实例的维度与矩阵合同，不以模块名代替一般覆盖结论。
- `PauliSymplectic`保留二进制辛空间、有限码实例及其代数结论；物理线路、带符号稳定子群与噪声保证按原研究边界另判。

[严格消费者](../../../verification/QatlibOpenQuestionsTests/QecReproductionContracts.lean)独立重述关键完整类型。源码存在、局部编译、完整公理审计和科学终点分别记录，当前实际验证只以收编记录及关联PR为准。
