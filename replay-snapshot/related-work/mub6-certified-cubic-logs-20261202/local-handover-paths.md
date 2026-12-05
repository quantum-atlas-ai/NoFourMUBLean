# 本机恢复位置

远端研究分支是 `pursue/mub6-certified-atlas`，研究 PR 为 #1946。先读取该分支的 `pursuits/mub6/HANDOVER.md`。

| 用途 | 路径（相对于用户主目录） |
| --- | --- |
| 推送分支工作树 | `.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203` |
| 独立 QA 工作树及已构建对象 | `.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202` |
| 同一工具链下的联合工程 | QA 工作树的 `.lake/mub6-joint/work/package` |
| 固定发布的 NoFourMUBS Git 检出 | `.qatlas-lean-lib/tmp/mub6-intake-20261201/no-four` |
| 原始构建日志及中间文件 | `.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202` |

`joined-fixed/` 对应已经尝试的首球分片布局；`joined-recursive/` 对应已复验输入流的新布局。旧全量构建在 `Slab00_08` 出现了实际 Lean 归约失败。后续分片还有个别对象编译成功，应按源码和对象摘要取用。新布局中有 33 个分片的证明源码变化，热工作树的标准模块当时仍可能是旧布局，以 Git 内交接快照的 MANIFEST 核对。

收口时已关闭 19 个本任务驱动、其子进程及 3 个本任务运行中的构建 scope。停止列表记于本目录的 `closeout-stopped.json`。退出文件缺失的目标不能算成功；部分较早的失败构建含有独立成功的子模块，以具名回执和 `.olean` 为准。会话恢复时重新确认资源和远端状态。
