# 第零种子 741 个原标签的连续删边核验

当前已核范围、完整回执及接续运行见[两条内核验证线的原始断点](tao-seed0-kernel-progress.json)。后续运行按回执中的原批次编号恢复，作业槽编号可随接续发生变化。每个已验批次的源及原生 Lean 对象摘要均收录于[逐批 JSONL 回执](tao-seed0-named-receipts.jsonl.gz)，解压后每行一个完整原序批次。

每个不同的原标签对唯一写成 $(a,b)$，其中 $0\le b<a<741$。按下三角顺序，这对的编号是 $a(a-1)/2+b$。全部 274,170 对以原标签、原球半径和原支撑图的正交及无偏掩码为输入。每对使用四个 32 位整数验证模长、梯度及位移界，并核对两个方向的原掩码。对图中已删的正交边或无偏边，证明对这两个球内任意实际相位向量都成立的相应排除。对角 741 对使用独立的同标签定理。[实际整数判据及双向连续结论](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0IntegerEdges.lean) · [同标签定理](../../../QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SameLabel.lean)

421 个具名输入模块各自认证一个完整原序行区间，每份涵盖 450 至 900 对。超过每份 900 对就须改切整行，因此部分模块只含一行。35 个串行作业分别处理 9 至 14 份输入模块，涵盖 6,419 至 9,163 对，每批再通过 `join_rows` 产生自己的连续区间定理。终端模块 `QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows` 将 35 个区间合成 `QatlibOpenQuestions.MUB6.Seed0Support.all_rows : RowRange 0 741`，再由 `labels_of_complete_range` 推出任何两个原标签的 `labelsPhysical`。421 份输入、35 份批次定理和 1 份末端消费者均有各自的源 SHA-256。[457 份源和 35 批的逐项清单](seed0-row-kernel-schedule.json) · [真实行生成](../experiments/seed0_integer_rows.py) · [逐批汇合与组包](../experiments/seed0_pair_batches.py)

已实核的原序端点包括前 32 行的 496 个不同标签对和原第 740 行的全部 740 对。两端的监督运行分别耗时 194.98、241.92 秒，峰值 RSS 分别为 2,461,816、2,477,424 KiB。每个端点消费者均只依赖 Lean 的三项标准公理。完整图中，Python 已重算出 231,782 个正交删边及 137,322 个无偏删边。各数表示对应关系下的无序对数，同一标签对可在两种关系中同时出现。全量内核回执按已成功的批次记载。[连续图与原始删边计数](seed0-stagec-no-two-cliques.md)

以下命令从 OQ 根目录重新生成全部源码及其清单，额外的 `--package /tmp/seed0-row-verifier` 会从当前科学提交和已锁的 runner 配置构造独立的远端分片输入。实际作业在专属 `mub6-seed0-rows` 检出中串行使用一个 Lean 线程及 3 GiB 预算。每批成功时，`SEED0_PAIR_JOB_OK` 回执记录原对的编号区间、源及 Lean 对象 SHA-256 与上一批的回执摘要。运行入口和已完成状态另随服务器实际结果更新。

```bash
python3 -B pursuits/mub6/experiments/seed0_pair_batches.py /tmp/seed0-pair-sources /tmp/seed0-rows.json
cmp /tmp/seed0-rows.json pursuits/mub6/notes/seed0-row-kernel-schedule.json
```

2026-12-01 15:37 UTC，OQ 服务端接收验证提交 `de740f8be9917281a7550ce3443c9cf37bba0927`，并列出 35 个顺序作业（`batch000` 至 `batch034`，job ID 22729 至 22763）。数学来源为 `9b481f75858d438c4850ff317615abbd5f01d58e`，完整分片科学提交为 `84d641c85934c27bd8b78d39896eb2faf988a3fb`。在新检出中已重验 38 份锁定输入，并将 3,849,829 字节的源码归档展开后逐份匹配 457 个 SHA-256。归档 SHA-256 为 `78fddd7ada78778ffd1bc15b6a2f0c8cbedc9325be860d325d010993cebb042d`，分片科学清单 SHA-256 为 `b6fe44c6b94b510727d3b3647c4aae1e7c7bf7eda3ee7f7bd8f5165856387fbd`。首个作业开始前，全量区间的内核回执仍待核。[35 批完整运行 #18736](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18736) · [首批](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18736/jobs/0) · [独立冻结的验证输入](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/de740f8be9917281a7550ce3443c9cf37bba0927/.gitea/scripts/refined-inputs.json)

本地普通共享池另使用实际原序行区间 $[0,1),[1,3),[3,4)$，对与全量包相同的平衡 `join_rows` 归并运行了严格消费者。这涵盖前四个标签的六个不同标签对和 `RowRange 0 4`；Lean 4.35.0 在单线程、3 GiB 预算下成功，耗时 248.79 秒、峰值 RSS 2,481,020 KiB，公理白名单通过。原始终端模块在第 35 批核验。可按下列命令将真实成功的作业回执写入单独目录。

```bash
git show de740f8be9917281a7550ce3443c9cf37bba0927:.gitea/scripts/refined-inputs.json > /tmp/seed0-pair-inputs.json
python3 -B pursuits/mub6/experiments/tao-clique/refined_readback.py 18736 \
  /tmp/seed0-pair-inputs.json pursuits/mub6/notes/seed0-row-kernel-schedule.json \
  /tmp/seed0-pair-receipts --wait
```

#18736 在首批取得了全部 457 个源码，但通用前置脚本在依赖准备前要求可准入 3,072 MiB。该检出对自己 26,847 个未共享文件进行干净文件页回收（4,157,756,908 字节），监督器实测可用值由 396 升至 3,046 MiB，仍在 Lean 启动前退出。该次完成的数学分片数为 0。[首次准入日志](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18736/jobs/0)

接续运行 #18836 于 2026-12-01 17:54 UTC 收到 35 个原序批次，首批 job 22921，验证提交 `675feea88433de6c0c34eb37639f8d395daf6b86`。准备阶段按实际 2,048 MiB 核实普通余量；内核按 2,880 MiB 单线程申请并执行。这个上限高于实际端点测试的约 2,423 MiB 峰值，也低于首批实测的 3,046 MiB 余量。每个对象由 Lake 的具名 `:olean` 输出提供实际文件位置和可核对的内容 SHA-256。科学清单、原数值判据及全部源码摘要相同，替换上面命令的运行号为 `18836`，即可续用同一回执目录。[35 批接续运行](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18836)

#18836 首批实际于 18:29:30 UTC 再次验证了同一源清单，随后合规地回收本检出 26,861 个未共享普通文件的干净页（4,157,772,899 字节）。普通 cgroup 余量从 170 MiB 升到 1,898、1,900 和 1,901 MiB，18:30:03 UTC 仍低于真正准备所需的 2,048 MiB，作业在启动 Lean 前结束。本次仍有 0 个完整远端行批次。已有两个端点的 1,236 对、本地四行归并、全 457 份源码及其 SHA 的覆盖范围如上。恢复 35 批时仍使用相同科学锁及回执目录；首批准备需实际 2,048 MiB，核验需实际 2,880 MiB。[#18836 首批准入日志](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18836/jobs/0)

18:46:09 UTC，同一构建主机在另一个实际 OQ 检出报告普通 cgroup 余量 5,290 MiB，首次重新高于本行核验的 2,880 MiB 需求。18:47 UTC 原 35 批以原验证提交 `675feea88433de6c0c34eb37639f8d395daf6b86` 原样恢复，首批 job 23093。仍在本专属检出取得实时资源准入后才运行内核；上述运行号更新为 `18861` 即可沿用同一哈希回执目录。[恢复后的 35 批 #18861](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18861)

#18861 的首批在克隆外部 checkout action 时收到 HTTP 502，数学脚本尚未执行。本仓权威 Git 直取的修补使用同一份独占检出实现、确切事件 SHA、持久缓存及科学源码清单。#18866 已以原 35 批恢复，验证提交 `a006b6bc694c04705a31a916c6efadb15cc6b361`，首批 job 23187，继续使用同一回执目录。[权威 OQ Git 直取的 35 批 #18866](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18866)

19:19:05 UTC，#18866 第一批通过，生成 `physicalBatch000 : RowRange 0 124`。对原前 124 个标签的所有 7,626 个不同标签对，两个方向上的连续删边含义均已具名验证。逐位复核同一支撑图及其精确整数见证，正交边缺失 6,522 对，无偏边缺失 4,961 对，其中 3,857 对在两种关系中均缺失。本批有 9 个真正的原序行模块、1 个区间归并和 1 个原图消费者。11 个具名目标的检查时间合计 452.508 秒，归并目标单独为 18.457 秒；首份回执 SHA-256 为 `119326871682b3e9fe8bfd87e46e453ad646eb77fc422cca4a88c29e1a4ef18d`。[含 11 个具名对象的首份回执及原图计数](seed0-named-row000-18866.json) · [原始运行日志](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18866/jobs/0)

#18891 的第二个原序批次已具名认证 `physicalBatch001 : RowRange 124 55`。与原首批的回执连接后，前 179 个标签的全部 15,931 对已具两个方向的实际物理结论。独立核对该前缀的原掩码和四个整数判据，可数出 14,677 个正交删边、8,731 个无偏删边及 7,477 个双重删边。此次 12 项具名目标的实测 RSS 均在 1,302,132 至 1,442,728 KiB，监督调用累计 513.506 秒。[第二批实际对象、峰值及累积原图计数](seed0-named-row001-18891.json)
