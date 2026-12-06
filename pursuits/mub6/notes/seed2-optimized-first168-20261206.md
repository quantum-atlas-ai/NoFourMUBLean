# Seed2 优化图的前 168 个物理行

两个独立写入目录的实际定理已在同一物理输入锁上接合。Lean 声明 `NoFourMUBs.KernelAtlas.Seed2Check.GrownConservative.CrossLane.through168` 的结论为 `BoundRows tab cfg pq t2cfg tq2 labs2 757 Tables.orth Tables.cross 0 168`。它覆盖 168 个原行、113,148 个含对角的上三角标签对。另有 589 个原行待物理验收。传递公理恰为 Classical.choice、Quot.sound、propext。[连续内核回执](seed2-optimized-first168-kernel-20261206.json)

| 编译范围 | 实际来源 | 原上三角对 | 生产模块 |
|---|---|---:|---:|
| [0,144) | 主写树，前 24 行复用已验原阈值证书 | 98,712 | 1,959 |
| [144,168) | 独立写树的原标签、240 个新算术 Part、原词与正反 O/U 四位 | 14,436 | 362 |
| [0,168) | 从两个真实输出路径导入区间定理，使用 `bound_join` | 113,148 | 1 个新组合 |

两棵树共用物理前向锁 `d092cab6fa12d830a064d7e43d31561e04b4fb70e37006b85e01d3a8aaee929e` 及优化图 `414b8ea173098ae70b28fe6d61fc06197763081aa72ddd96836350cfaa229989`。独立线原 672 个 O 和 2,321 个 U 联合提示中，优化后实际需要的 592 个 O 和 1,236 个 U 已逐字核验。系统硬限制为每次 1 CPU、4 GiB，独立算术 Part 的最高峰值为 2,220,048 KiB。连续组合编译耗时 20.54 秒，峰值 2,065,184 KiB，退出码 0。实际 OLean SHA-256 为 `c303b42eb884e9c1fe7d44fb9f3817525ffcd2e0d098809fac7bef63ec624031`。[独立线预检](seed2-optimized-parallel-lane144-168-preflight-20261206.json) · [前 144 行回执](seed2-optimized-first144-kernel-20261206.json)

交叉验证重新计算两边 2,321 个生产者各自的 setup，核验源、直接父回执、输出 OLean 及退出码。合并时核对 1,044 个前向模块和 404 个补充公共角色。实测独立进程同时申请正在使用的队列锁和写入锁时均被拒绝；把另一个真实 OLean 错绑到 `Tables` 导入名也被拒绝。首次 Python 读数器保留主树路径，旧包装器在 Lean 生产完成后退出 1。修复后的独立读回验证全部 362 个私有 setup 和 24 个原行，退出 0，已验算术重复计算次数为零。原空读数和补救记录保存在增量源码包的 `audit/diagnostics/`。[增量源码与独立验证记录](seed2-optimized-rows144-168-sources-20261206.tar.gz)

公开回执的 SHA-256 为 `e54cf297deaaf52ed49f3a959b5fad4044cebb09a0d6b38100f080a3b287f469`。增量包含 362 个新增物理模块和一个桥接模块，其 SHA-256 为 `96d2205bc1340ac71f4f3d494acfe4f1bdca3e4e7e30c40fc2882669ed0eb7b0`。包内 `base.json` 将前驱源码绑定到 SHA-256 `80c9671d7cf5de7cd869b4e48445f2b28b46eda41b2acf9549e22ebef957992e`。[前驱源码包](seed2-optimized-first144-sources-20261206.tar.gz)
