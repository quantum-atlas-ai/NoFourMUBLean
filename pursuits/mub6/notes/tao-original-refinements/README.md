# Tao 筛 24、48、96 等分层的原始候选和模板见证

## 2026-12-03 本机续验

原序第 8 至 10 号批次的六个 M=24 候选分类模块和两个模板适配模块均已在锁定 Lean 4.35 下构建。与前八批合并，M=24 已核候选区间为 `[0,270336)`，模板区间为 `[0,3072)`。本机核对了冻结输入的传递源文件与三个实际 Lean 对象的 SHA-256。第 8 号批次的远端尝试曾在启动时因换机缺失前批缓存回执而中止；本机回执单列。完整三层仍需后续批次。[本机验证回执](named-local-continuation.json) · [冻结验证提交](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/42ef564d192b4b564f0f3aa0f49a6eee445e032d/.gitea/scripts/refined-inputs.json)

## 2026-12-02 归并复核

[八批具名回执](named-prefix-m24-18893.json) 记录 24 等分层原序 `[0,196608)` 与模板适配 `[0,2304)`。该回执包含实际构建编号、原源码和产物摘要以及逐批前驱。以下原始记录保留其写入时的进度和覆盖范围。

当前已核范围、完整回执及接续运行见[两条内核验证线的原始断点](../tao-seed0-kernel-progress.json)。后续运行按回执中的原批次编号恢复，作业槽编号可随接续发生变化。每个已验批次的源及原生 Lean 对象摘要均收录于[逐批 JSONL 回执](../tao-seed0-named-receipts.jsonl.gz)，解压后每行一个完整原序批次。

候选编号使用发布者实际遍历的顺序。设 $s$ 是上一层存活数组的下标，$t$ 为五个二进制子位组成的整数，第一个坐标为最高位，则本层候选下标为 $32s+t$。其第 $i$ 个源坐标为父坐标的两倍加该子位。表中另存了原始五位坐标的高位在前 $M$ 进制整数。96 等分原格编号可超过 32 位，候选行摘要按无符号 64 位小端整数依次计算。

| 等分数 | 真实父项 | 原序候选 | 删除 | 保留 | 实际使用的模板 |
|---:|---:|---:|---:|---:|---:|
| 24 | 24,240 | 775,680 | 758,940 | 16,740 | 9,611 |
| 48 | 16,740 | 535,680 | 527,520 | 8,160 | 11,860 |
| 96 | 8,160 | 261,120 | 254,850 | 6,270 | 5,631 |

从 [M=12 实际保留数组](../tao-m12-original-transport.md)出发，按既有整数筛的六列顺序产生三层真实候选；以第一列能证明排除的列为见证。每条删除记录保存公开模板下标、六列之一、坐标排列、共轭标志。逐坐标由欧几里得除法提取整数绕数，要求余数为零。保留记录保存该层发布数组中的原下标。三个二进制文件合计约 3.9 MiB。[生成与完整查询程序](../../experiments/tao-clique/refined_transport.py)

独立读回每个二进制记录时，按父序和五个子位重新解码源坐标，无需重新排序或选择列。对全部 1,572,480 个候选检查其原始格编号互不重复，对 1,541,310 次删除重算五个整数方程，对各层的每个保留下标检查恰好出现一次。上一层的保留数组按发布顺序成为下一层的父数组。三个新层的父序与保留数组均命中公开 JSON 摘要，最后一层的 6,270 个五位坐标命中 `d90f162b86f38d7668bfb0ac3c1f0bde51254a5b9da7473ec71829840f4a8dbf`。清单还包括每一层的原候选次序、原始二进制及压缩件摘要、分列与绕数计数。[原始记录清单](refined-transport.json)

Lean 的真实输入表直接复用前一级的保留函数。`initial_link` 对齐 12→24；`parent_links` 对齐 24→48 与 48→96。[输入表](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinedTables.lean) · [原始整数匹配检查器](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinedTransport.lean)

本地普通 1 线程共享池以 Lean 4.35.0 核验了每层最前、中间、最后各 512 个真实候选，即三层合计 4,608 个不同候选。首段三个净核时间分别为 12.966、12.111、10.819 秒；中间分别为 22.509、22.120、15.659 秒；末段分别为 27.350、21.696、16.803 秒。96 等分层后段实际原始 ID 达到 8,146,534,227。外层两批严格监督调用分别耗时 87.89 秒与 178.87 秒，最高峰值 RSS 为 1,687,880 KiB，各区间定理都通过三个标准公理的白名单检查。

按早、中、末样本等权估算，全量源匹配在单个相同处理核心约需 8.81、5.42、2.04 小时，三层合计约 16.27 核时；分片、首次导入、物理归并、持久缓存及远端调度所需时间另计。完整数字证书已经生成，以上是本地抽样的内核范围和对全量成本的估算。

[全量具名计划](kernel-schedule.json)固定 186 个模块的 SHA-256，并将实际候选、模板适配、逐层物理分类和最终消费者编排为 56 个串行作业。M=24、48、96 的有限模块上限分别为 12,288、16,384、20,480 个真实候选。一个作业通常检查两个有限模块，再核少量引用既有数值证明的模板适配器，随后释放 runner，使其他研究可以穿插运行。后续层直接引用已核模板的确切模块名；原始模板的正文和有限源匹配可以分别复现。[全量生成器](../../experiments/tao-clique/refined_kernel_plan.py)

数学消费者 `from_twelve_to_terminal` 已在普通 1 线程共享池、3 GiB 上限下严格重放，退出码为 0，耗时 153.71 秒，峰值 RSS 1,741,140 KiB。给定三层实际物理分类和一个无偏点的真实 M=12 保留盒，它将该点经过闭盒二分和实际父序传至 6,270 个确切末格之一。[真实闭盒细分与连续传递](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoRefinementGeometry.lean)

普通共享池还对实际 $M=24$ 候选 313,376 做了贯通至连续原盒的严格检验。它的原格编号为 3,462,110，五位坐标为 $(10,10,10,14,14)$。使用第 0 列、真实数值模板 9,610、反序置换、共轭及五个绕数 $(1,1,1,1,1)$，内核证出了这整个闭相位盒的排除命题。检验源直接导入含 11 个实际数值模板的末段，亦重放了 7,776 个粗父格的覆盖、单位模复向量到五维实相位的归一化以及四层物理分类推出一个明确属于 6,270 个末格的下标。末项仍以四层全量物理分类为前提。Lean 4.35.0 退出码为 0，耗时 182.79 秒，峰值 RSS 2,687,752 KiB，列出的四项定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。[实际连续原盒消费者](PhysicalSpot.lean) · [原复向量至末格的定理](../../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoUnbiasedTerminal.lean)

本次严格检验的消费源 SHA-256 为 `d96d20c634f0fcff5bd3b38b032a7a8a82e02c9d1a2312f7f7e7699703e5aa02`；两项生成输入 `Level24From9600` 和 `Adapter24From9600` 的 SHA-256 分别为 `de69b6781d1670bd73142ac05a76c97c5acfe9b628b4452789055cd3f615a8cc` 和 `285f2d4794676f5761b7ff773ca2e23907340c6d9795732d30e86fad79b64c3f`。这三项都能从仓内材料再现。云端断点运行的逐批读回程序校验原序区间、每个源模块 SHA-256、Lean 目标文件 SHA-256 及上一批的回执摘要。[分片回执核查](../../experiments/tao-clique/refined_readback.py)

2026-12-01 14:58 UTC，OQ 接收了这 56 个串行作业，远端读回的验证提交为 `ed1e730118d766321267c3366efc9b6f33aed269`，科学输入提交为 `9bf7007019f7f04e240bf857d6f6f31698057d06`。第 0 个作业先校验 50 份仓内输入及 258 份生成源的字节摘要，再用唯一的核线程和 3 GiB 上限具名构建 `TaoM12OriginalRange0`（原 M=12 格编号 0 至 31,103），随后才检查 M=24 的前 24,576 个候选。它使用先前完成全部 27,854 个数值模板的专用持久检出。独立的 M=12 全量作业在另一份检出中验证全部 248,832 个原格。[后三层核验运行 #18695](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18695) · [M=12 全量核验 #18656](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18656) · [五级数值模板核验 #18649](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18649)

提交派发时，服务端已经按 `batch000` 至 `batch055` 列出全数 56 个作业，job ID 22633 至 22688。首批尚在等待 runner，完整分层物理定理与末格消费者的具名运行仍待核。每批成功时会在原日志中给出 `TAO_REFINEMENT_JOB_OK` 和可逐项验证的源文件、Lean 对象及上一批回执 SHA-256。分片计划 SHA-256 为 `11f8bbd6098c5e184bbfd6a201db78ed325efc051125aff2a44cc7654f71770c`，生成源码归档 SHA-256 为 `2a639335ef3134094f1a8ebc376090ec185fcf9139beb65cf47f2191cc37f9ae`。用下列命令将真实成功的分片回读至本地目录，发生中断时可沿用已验回执。[首批与后续 55 份回执入口](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18695/jobs/0) · [冻结输入清单](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/ed1e730118d766321267c3366efc9b6f33aed269/.gitea/scripts/refined-inputs.json)

```bash
git show ed1e730118d766321267c3366efc9b6f33aed269:.gitea/scripts/refined-inputs.json > /tmp/tao-refined-inputs.json
python3 -B pursuits/mub6/experiments/tao-clique/refined_readback.py 18695 \
  /tmp/tao-refined-inputs.json pursuits/mub6/notes/tao-original-refinements/kernel-schedule.json \
  /tmp/tao-refined-receipts --wait
```

#18695 的首批在 17:00:39 UTC 结束。前置源 `TaoM12OriginalRange0` 经 Lake 正常构建成功，随后核验脚本要求其 `.olean` 必须出现在检出的传统构建目录。Lake 原生缓存可以直接提供模块对象，因此这个附加路径条件使作业失败。当次没有完整分片回执，也没有执行 M=24 后续格段。现运行改用 `lake --json query +完整模块名:olean`，由 Lake 返回具体目标的真实对象路径。每份回执保存该对象的源 SHA-256、内容 SHA-256 与相对存储位置。原科学清单和 56 个区间保持同一摘要。[原首批记录](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18695/jobs/0) · [正式目标的对象读回实现](../../experiments/tao-clique/refined_job.py)

接续运行 #18792 使用同一 56 批工作流，17:14 UTC 服务端确认验证提交 `92c5c5e56abb24ed80437ab5463ab87f4e0d5b9f`、首批 job 22822。此前没有成功的整批，故从 batch000 开始。后续若中断，读回程序先核已完成的连续回执及其摘要链，以 Gitea 的 `resume_from` 输入选择首个未完成批次，同一检出会按对象内容与源 SHA-256 验证已有分片。该运行取代 #18695。在上面的读回命令中改用编号 `18792` 并沿用同一回执目录即可。[接续运行及批次回执](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18792)

#18792 随后在 3,072 MiB 的统一前置门槛停止，尚未运行变更后的 Lake 目标查询。该检出对自己 193,127 个单链接普通文件做了干净页回收（11,594,642,662 字节），cgroup 余量由 116 MiB 升到 2,293–2,296 MiB。接续 #18850 按实际阶段申请资源：准备和具名 M=12 原始区间各 2,048 MiB，三级原编号区间 2,176 MiB，连续物理消费者与模板适配阶段 2,880 MiB。各额定值同时传给单核监督器和余量检查；哈希完全相同的科学清单仍划分为原 56 批。18:18 UTC Gitea 已接收验证提交 `3fd213adfa8077a2d8295a910622db5515a0647a`，首批 job 22969。原始回执目录可直接将编号改为 `18850` 后续读回。[分阶段接续任务 #18850](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18850)

首个真正完整的 $M=24$ 具名源码分片 $[0,12{,}288)$ 已在本地按原依赖定义逐项重放。它覆盖前 384 个父项的全部 32 个孩子：11,957 个有模板拒绝，331 个为实际保留项，涉及 4,133 个不同模板及六列。原片 SHA-256 为 `67706db636f24b4739efed3ab68503f59602b3d374543033b89ad4d11ad25ab1`；原片及传递依赖均与云端冻结清单匹配，只从预备环境导入 Lean 和相同版本的 Mathlib。Lean 4.35.0 在普通共享池中以一个线程、2,176 MiB 限额验证定理 `M24Range0to12288.all_originals`，只依赖三项标准公理。监督调用退出 0，耗时 753.57 秒，最大 RSS 1,564,008 KiB。外部 Mathlib 的精确版本、实际原始坐标分类和重放源摘要见回执；远端具名对象另计。[第一批原序整片的本地内核回执](m24-first-batch-local.json)

第二个完整的 $M=24$ 具名源码分片 $[12{,}288,24{,}576)$ 随后在同一普通预算下通过。这一片含 12,066 个实际原盒拒绝和 222 个实际保留项，耗时 753.98 秒，峰值 RSS 1,659,268 KiB，公理仍为三项标准公理。由此覆盖首批的全部 24,576 个候选，即前 768 个实际父项的全部孩子；合计 24,023 个拒绝、553 个保留，使用 5,846 个不同发布模板。各段定理分别严格重放，云端独立具名对象的回执按其实际运行记录。[两段准确范围、源哈希及峰值](m24-first-batch-local.json)

#18850 的首批 job 22969 于 18:53:31 UTC 完成。按冻结清单独立核对的整批回执 SHA-256 为 `6dc1d0e584dcae113f9414a8b321c048f782635b380279189065453942d4b8bb`。原 M=12 首区间的缓存对象与 #18656 原物逐字相同；M=24 两个原序片的实际具名 Lean 对象分别为 231,312 字节及 231,320 字节，检查用时 156.664 及 158.545 秒。由此原始 M=24 区间 $[0,24{,}576)$ 取得与上述两个独立本地来源核验相符的远端具名回执。其余区间随同一 56 批工作流继续。[官方首批](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18850/jobs/0) · [三项实际对象与首份哈希链回执](named-job000-18850.json)

#18850 的 batch001 在下载外部 `gitea.com/actions/checkout` 时收到 HTTP 502，未进入分片脚本。首批成功的三个对象与回执已经保全。接续工作流直接使用 OQ 自身冻结的加锁检出脚本，Git 从本仓权威服务器取事件指定的提交，检出后核对 SHA；持久缓存及原独占锁继续生效。#18865 实际带入 `resume_from=1`，服务端跳过已完成的 batch000，再从 job 23132 开始 batch001。恢复检查先将已有整批回执 `6dc1d0e5…` 与原科学锁核对，以便后续证据继续同一哈希链。[跳过首批的接续运行 #18865](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18865) · [权威 Git 检出与断点调度源](../../experiments/tao-clique/refined_ci_package.py)

19:08:19 UTC，#18865 的 batch001 首次在权威 Git 直接检出下完成具名续跑，回执 `95f198803e706cc3524d4f564c617beaf50b81dcfd2182144ec0ecae64a6c29f` 的前驱即原首批 `6dc1d0e5…`。M=24 原序范围现为 $[0,49{,}152)$，已含 4 个不同原片的具名对象。该批还证得对所有模板下标 0 至 383，可取正确等级、五坐标逐一一致且通过实际数值判据的模板。模板适配 `Adapter24From0` 的 `.olean` 有 154,416 字节，实际检查 89.337 秒。[断点后的完整具名回执](named-job001-18865.json) · [第二批原日志](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18865/jobs/1)

从 OQ 根目录重新生成并读回所有源证书。任取原序区间均可生成为对应的 Lean 检查文件。示例覆盖最后一级的首 512 条原始候选。

```bash
exp=pursuits/mub6/experiments/tao-clique
data=pursuits/mub6/notes/tao-original-refinements
python3 -B "$exp/refined_transport.py" replay /tmp/tao-refined
python3 -B "$exp/refined_transport.py" check "$data"
python3 -B "$exp/refined_kernel_plan.py" "$data" /tmp/tao-full-sources /tmp/tao-kernel-schedule.json
python3 -B "$exp/refined_transport.py" lookup "$data" 96 511
python3 -B "$exp/export_refined_transport_lean.py" "$data" shard 96 0 512 /tmp/Refined96First512.lean
```
