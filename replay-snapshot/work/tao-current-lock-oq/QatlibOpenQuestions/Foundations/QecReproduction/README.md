# 有限矩阵的私有主元列

```lean
import QatlibOpenQuestions.Foundations.QecReproduction.PivotRank
```

`QecReproduction.rank_eq_card_of_private_pivots` 对任意域上的有限矩阵成立：每行有一个取值为1、其他行在该列取值为0的主元列，即可推出矩阵秩等于行数。它不依赖纠错码模型或OpenQuestions层。

来源、固定提交、采用与验证范围见唯一的[收编记录](../../../pursuits/qec-reproduction/consolidation.md)。原命名空间保持以便追溯；后续通用闭包晋升单独处理。
