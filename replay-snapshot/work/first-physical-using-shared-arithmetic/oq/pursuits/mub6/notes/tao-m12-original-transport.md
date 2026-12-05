# Tao 筛在 12 等分层的全部原始盒与连续删盒模板

将原始五位坐标 $(b_0,\ldots,b_4)$ 按高位在前解释为 12 进制数 $n$，可直接查询 $0\le n<248832$ 的每一个盒。原筛只测试 6 等分层存活父盒的孩子。[完整源编号证书](tao-m12-original-transport.bin.gz)

| 条目 | 个数 | 所存证据 |
|---|---:|---|
| 6 等分层已删父盒的孩子 | 8,448 | 用逐坐标 $b_i/2$ 向下取整的 6 进制编号查询真实父级存活表 |
| 12 等分层实际保留 | 24,240 | 原程序返回数组中的下标，逐条映回原始编号 |
| 12 等分层实际删除 | 216,144 | 列、已核模板下标、五坐标置换、共轭位和可重构的五个整数绕数 |
| 原始域合计 | 248,832 | 每个编号恰有一个记录 |

使用已收录的[整数筛](../experiments/tao-clique/integer_sieve.py)，依照原父盒顺序产生每个父盒的 32 个孩子，再按原有的六列顺序选择第一个能严格删盒的列。6 等分层 7,512 个父项的原顺序 JSON 摘要为 `9a2ff973a961d102884a3e6af43bdfd564a3fd0b28579b8044c0bf7136c0d5cb`，12 等分层 24,240 个保留项为 `971664f0f492de431b08f7969c3068befb3e2410eaeb9fd144adc6cf09369aea`。两者与发布数据一致。逐盒选择的列是此次精确回放的见证。[原始集合回执](../experiments/tao-clique/graph.json) · [完整提取与查询](../experiments/tao-clique/m12_transport.py)

对于源坐标 $b$、所选列的指数 $e$，先按 $(b_i-4e_i)\bmod12$ 排序；在排序结果与倒序共轭 $11-d$ 中选字典序较小者。相等时保留直接排序，坐标相等时按原下标稳定排序。排序或倒序产生实际置换 $p$。对每个 $i$ 重算整数 $w_i$ 并核查

$$
3(2b_{p(i)}+1)-24e_{p(i)}
 = s\,3(2d_i+1)+72w_i,\qquad s\in\{-1,1\}.
$$

这些等式逐项就是连续转移 `TaoBoxes.original_of_matches` 在 $m=12$ 时使用的 `Matches`。Lean 从记录中读取实际列和 747 种已核模板的下标。120 个置换的正向与逆向表均有全称逆律。绕数由左、右两个整数之差除以 72 取得，内核同时要求余数为零。[有限匹配检查器](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12Transport.lean) · [连续转移](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoBoxProfiles.lean)

逐条回放完整 240,384 个实际输入后，二进制证书的未压缩 SHA-256 为 `ceebe62d82bd66f9424e92d28e18f3edc98338b4e9315f586ab861f07cc691b6`，固定 gzip 的 SHA-256 为 `7538c23cff96b62ea385366adc959f4e369cf35243b34f35a859cba9de50d483`。原模板压缩包 SHA-256 为 `781c8f99354a263ea9729e29c0ca7666031139fe9e71faef166270b07abae75c`。实际压缩证书占 695,450 字节。编号 0 的父盒已删，编号 52 是原数组的第 0 个保留项，编号 4 由第 0 列映到第 0 个已核模板。编号 67 的五位坐标为 $(0,0,0,5,7)$，在第 1 列使用模板 234、倒序置换、共轭及绕数 $(0,0,0,0,1)$。全域 216,144 次删除实际使用了全部 747 个模板，其中 108,158 条取共轭。

本地 Lean 4.35.0 对完整 `[0,1024)` 区间核验了 894 个真实拒绝、74 个实际保留和 56 个已删祖先；该区间包含全部六种列选择、281 种不同模板及 164 个共轭见证。连续四片的核内时间为 12.977 秒，监督调用耗时 57.91 秒，峰值 RSS 为 1,136,528 KiB。全域划为八个不重叠的实际模块，每片覆盖连续 31,104 个编号，各自以最多 256 个编号切分布尔计算。全域消费者按源编号选择对应的区间定理。[首个完整区间](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12OriginalPilot.lean) · [八片源文件摘要](tao-m12-full-source-manifest.json) · [全域消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12AllOriginals.lean)

本仓使用相同的 747 个连续模板声明及其原验证定理，将每个证书的等级和五个坐标逐一对齐上述目录。本地 Lean 4.35.0 按真实依赖的源码合并重放了 747 个既有数值证书和全部 3,735 个坐标等式，随后通过起始 1,024 个原始输入的连续闭盒消费者及公理白名单。严格警告模式退出码为 0，监督调用用时 345.13 秒，峰值 RSS 为 2,789,180 KiB。对于整个源域，八片原格分类已一起成功导入；将该具名有限总汇与 747 个数值模板接合的连续闭盒消费者另在下述后三级运行中检查。[747 个模板的连续消费者](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12PhysicalProfiles.lean) · [全部原始闭盒](../../../QatlibOpenQuestions/OpenQuestions/MUB6/TaoM12FullPhysical.lean)

2026-12-01 16:04:48 UTC，OQ 远端的 M=12 源域具名运行成功结束。Lean 4.35.0 在科学提交 `59b296817afac8e25b6f478f4694096abf1c25eb` 上，先具名构建了 `TaoM12Transport`，再依次构建八个各覆盖 31,104 个不同原编号的模块，最后将八项正式导入 `TaoM12AllOriginals`。定理 `QatlibOpenQuestions.MUB6.TaoM12.all_originals` 量化全部 $12^5=248,832$ 个原始格编号。若其 M=6 父格存活，它给出真实保留下标，或实际数值模板、源列、五坐标置换、共轭标志和五个整数绕数的匹配。十个具名监督调用累计 3,464.24 秒，峰值 RSS 1,884,852 KiB；末端汇合模块为 35.96 秒、855,180 KiB。逐项读回的 17 个输入文件 SHA-256 均与当次科学提交相符。整个 M=12 源域得到有限分类；整层连续闭盒定理 `all_originals_physical` 另列于 #18695 第 8 批（从 0 开始）。[运行 #18656](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18656) · [十项具名回执、逐段计数与输入摘要](tao-m12-named-kernels-18656.json) · [后续闭盒与末格核验](tao-original-refinements/README.md)

另于 2026-12-01 16:30 UTC 派发了整层连续闭盒的独立具名验证。它沿用 #18656 的同一持久检出，绑定原 17 个哈希及物理消费者的传递闭包，合计 36 个不同输入；源中明确核对 747 对实际数值单元及证明。首步读取原十个 Lean 对象的 SHA-256、大小和修改时间，并要求 `lake --no-build build` 能直接加载原有限总汇。若这些原始对象仍有效，作业将构建 `TaoM12PhysicalProfiles`、`TaoM12FullPhysical` 及完全量化的严格消费者，再核对原十个对象保持同一身份。提交时服务端读回验证 SHA `e8eb14294307762561b528064295ba53a1e59480`，job 22787 已排队。[独立物理验证 #18759](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18759) · [具名严格消费者](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/e8eb14294307762561b528064295ba53a1e59480/verification/QatlibOpenQuestionsTests/MUB6TaoM12WarmFull.lean)

#18759 后续读回了原十个具名目标的全部热对象、各自大小和 SHA-256，且核对了旧输入及 747 个实际单元。整层有限总汇 `.olean` 为 9,032 字节，SHA-256 为 `b2016a14c7b8b81aab2943ff28ecc95cc9fa4774902f1f83556fb1ec8845e633`。在进入 Lean 前，普通 cgroup 余量为 735 MiB。本检出释放了自己 192,929 个非共享普通文件的干净缓存页，余量稳定于 2,751–2,753 MiB，低于 3,072 MiB 的监督预算。因此此次只取得源和热对象证据。整层物理核验仍由后三级接续运行 #18792 的第 8 批（从 0 开始）承担。[十个实际热对象与准入回执](tao-m12-named-kernels-18656.json) · [后三级接续 #18792](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18792)

2026-12-01 21:30 UTC 读回，#18785 的附件已实际取回，十个有限分类 `.olean` 共 4,524,880 字节，均与原受测源码和 Lake 输入哈希相符。整层连续物理消费者的独立重放 #18916 先核对了 37 个输入及 747 对数值模板。该次可用余量为 9,120 MiB，监督器将 Lake 通用查询估算为整仓 8,192 MiB 门禁，在 Lean 执行前拒绝。接续 #18935 已改用监督器识别的具名 `lake build +模块:olean`；读取原对象的阶段启用 `--no-build`，并核对每项 Lean 源码、编译产物与原生 `depHash`。该作业与后三级及第 0 图各使用单独持久检出。当前 #18935 仍排队，物理作业与附件作业分别为 23493、23494。[已取回的原生产物](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18785/artifacts/2) · [首次重放 #18916](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18916) · [具名重放 #18935](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/actions/runs/18935) · [固定验证源码](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question/src/commit/433c7ec45cd2ebbdde2f90670fbe7d19c37a843e/.gitea/scripts/m12-physical-warm.py)

从 OQ 仓根复核指定编号，或者重新生成全域命名模块与清单。

```bash
dir=pursuits/mub6/experiments/tao-clique
data=pursuits/mub6/notes/tao-m12-original-transport.bin.gz
python3 -B "$dir/m12_transport.py" lookup "$data" 52
python3 -B "$dir/m12_transport.py" replay /tmp/m12-original-transport.bin.gz
python3 -B "$dir/export_m12_transport_lean.py" "$data" full /tmp/m12-ranges /tmp/m12-ranges.json
python3 -B "$dir/export_m12_transport_lean.py" "$data" physical /tmp/m12-physics
```
