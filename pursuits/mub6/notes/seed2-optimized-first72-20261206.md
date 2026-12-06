# Seed2 优化保守图的前 72 个物理行

Lean 已在原阈值前向对象上核验 `NoFourMUBs.KernelAtlas.Seed2Check.GrownConservative.Progress.through072`。其结论是 `BoundRows tab cfg pq t2cfg tq2 labs2 757 Tables.orth Tables.cross 0 72`，涵盖 51,948 个含对角的原上三角标签对。通过 `Lean.collectAxioms` 读到的公理为 `Classical.choice`、`Quot.sound` 和 `propext`。该连续对象的 SHA-256 为 `9ec4b96bab0dde543007fa2ec214a1a9007a9547e17320dca5acb44f49f50ce9`。在此回执中，余下 685 行尚待实际物理核验。[连续内核回执](seed2-optimized-first72-kernel-20261206.json)

| 原行（左闭右开） | 核验方式 | 上三角对 |
|---|---|---:|
| [0,24) | 用已验 GrowRow 运输原阈值证书，逐对检查原词及新图四位 | 17,892 |
| [24,48) | 优化后直接核验 288 个算术 Part，再核验原词及四位 | 17,316 |
| [48,72) | 优化后直接核验 269 个算术 Part，再核验原词及四位 | 16,740 |

原 96-bit 捕获图的 SHA-256 为 `21df1447238835a3f0aa499be1bd214276ee73aa2d3d4b4f3ae0f44ba61a15b7`。三段均使用同一张优化保守超图 `414b8ea173098ae70b28fe6d61fc06197763081aa72ddd96836350cfaa229989`、同一实际物理前向对象 `d092cab6fa12d830a064d7e43d31561e04b4fb70e37006b85e01d3a8aaee929e`。该超图的无双六团已有独立具名内核证明。[原捕获图](seed2-physical-96bit-actual-graph-20261206.json) · [优化图内核回执](seed2-optimized-color-kernel-20261206.json)

源码包包含 828 个实际物理证明节点的精确 Lean 输入、每个生产者的源/导入/输出摘要、三个独立区间回执和原运行脚本。包的 SHA-256 为 `e41a00592b0d25f1aa13e17fe46971df4853cd351b2f46c9743fb9db9ec59c67`。其中 `sources.json` 逐模块对应 SHA-256，`receipts/` 记录每项 setup 与导入对象；运行脚本通过记录的摘要检查已有的同锁优化图、原阈值 OLean 和旧着色对象。仓库工作树基线为 `85f48979e4803ecc4e22dd403747caba73c092fe`，根工具链文件、Lake manifest 的 SHA-256 分别为 `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` 与 `e3212c8d273aeab6d5cc08ba1119d34580e5beb3488a6a353d0fca22d7354bca`。根文件摘要用于识别仓库，物理模块实际导入由上述前向对象锁决定。[源码及逐模块回执](seed2-optimized-first72-sources-20261206.tar.gz) · [较早的 48 行回执](seed2-optimized-first48-kernel-20261206.json)

同锁运行使用单写者、1 CPU 与 4 GiB cgroup。在完整暖工作区从 `.replay/flexgate-development-20261205/seed2-conservative-graph-lean-candidate/` 运行 `python3 -B archive_join.py --through 72` 可只读重核对象、区间数据与原索引，并检查冻结回执内容一致。该回执的 SHA-256 为 `8316a8a3a4d0f6fab580f466c6234a0a81f9a26f849738482f26656aafb50221`。
