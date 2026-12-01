# 第零种子 741 个原标签的连续删边核验

每个不同的原标签对唯一写成 $(a,b)$，其中 $0\le b<a<741$。按下三角顺序，这对的编号是 $a(a-1)/2+b$。全部 274,170 对以原标签、原球半径和原支撑图的正交及无偏掩码为输入。每对使用四个 32 位整数验证模长、梯度及位移界，并核对两个方向的原掩码。对图中已删的正交边或无偏边，证明对这两个球内任意实际相位向量都成立的相应排除。对角 741 对使用独立的同标签定理。[实际整数判据及双向连续结论](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0IntegerEdges.lean) · [同标签定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SameLabel.lean)

421 个具名输入模块各自认证一个完整原序行区间，每份涵盖 450 至 900 对。超过每份 900 对就须改切整行，因此部分模块只含一行。35 个串行作业分别处理 9 至 14 份输入模块，涵盖 6,419 至 9,163 对，每批再通过 `join_rows` 产生自己的连续区间定理。终端模块 `QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows` 将 35 个区间合成 `QatlibOpenQuestions.MUB6.Seed0Support.all_rows : RowRange 0 741`，再由 `labels_of_complete_range` 推出任何两个原标签的 `labelsPhysical`。421 份输入、35 份批次定理和 1 份末端消费者均有各自的源 SHA-256。[457 份源和 35 批的逐项清单](seed0-row-kernel-schedule.json) · [真实行生成](../experiments/seed0_integer_rows.py) · [逐批汇合与组包](../experiments/seed0_pair_batches.py)

已实核的原序端点包括前 32 行的 496 个不同标签对和原第 740 行的全部 740 对。两端的监督运行分别耗时 194.98、241.92 秒，峰值 RSS 分别为 2,461,816、2,477,424 KiB。每个端点消费者均只依赖 Lean 的三项标准公理。完整图中，Python 已重算出 231,782 个正交删边及 137,322 个无偏删边。各数表示对应关系下的无序对数，同一标签对可在两种关系中同时出现。全量内核回执按已成功的批次记载。[连续图与原始删边计数](seed0-stagec-no-two-cliques.md)

以下命令从 OQ 根目录重新生成全部源码及其清单，额外的 `--package /tmp/seed0-row-verifier` 会从当前科学提交和已锁的 runner 配置构造独立的远端分片输入。实际作业在专属 `mub6-seed0-rows` 检出中串行使用一个 Lean 线程及 3 GiB 预算。每批成功时，`SEED0_PAIR_JOB_OK` 回执记录原对的编号区间、源及 Lean 对象 SHA-256 与上一批的回执摘要。运行入口和已完成状态另随服务器实际结果更新。

```bash
python3 -B pursuits/mub6/experiments/seed0_pair_batches.py /tmp/seed0-pair-sources /tmp/seed0-rows.json
cmp /tmp/seed0-rows.json pursuits/mub6/notes/seed0-row-kernel-schedule.json
```
