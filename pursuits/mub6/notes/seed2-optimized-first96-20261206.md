# Seed2 优化保守图的前 96 个物理行

`NoFourMUBs.KernelAtlas.Seed2Check.GrownConservative.Progress.through096` 在原阈值物理锁和同一优化图上通过 Lean 内核检查。其类型为 `BoundRows tab cfg pq t2cfg tq2 labs2 757 Tables.orth Tables.cross 0 96`。96 行合计有 68,112 个含对角的上三角标签对。具名声明传递依赖 Classical.choice、Quot.sound、propext；此回执之外尚有 661 行。[连续内核回执](seed2-optimized-first96-kernel-20261206.json)

本次新验 [72,96) 的 16,164 个标签对。原 585 个 O、3,134 个 U 联合提示中，优化后实际需要的 517 个 O、1,631 个 U 提示已逐项比对。264 个新算术 Part 逐项通过，每行的完整 RowCert、原提示消费者和正反 O/U 四位绑定均已验收。区间回执 SHA-256 为 `e5cbc95b4c2e06dca97bb543b492bdc91d08263de952cbdda0c2b020354e070a`。前 72 行对象按实际依赖摘要复用。[前 72 行记录](seed2-optimized-first72-20261206.md)

连续组合的实际 OLean SHA-256 为 `ad0f3ac96f2a25ee815beaca186c126743a6fd4b83759b76b4e55030aa8c3ce3`，回执 SHA-256 为 `d33109d677999a2ee83104c6d6c7023c5584d5d242f6aa28ca7dd094e219423b`。独立归档含完整 1,214 个物理模块的 Lean 源码、逐模块实际导入摘要、冻结的分段原索引证据和工具。源码包 SHA-256 为 `1603818f2d3358b93eb82b5804bbe268305220b47ebf3a87cd384a10d1ffb50c`。在相应暖工作区运行 `python3 -B archive_join.py --through 96` 可复查。[源码和逐模块回执](seed2-optimized-first96-sources-20261206.tar.gz)
