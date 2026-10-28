# MUB6 成果吸收清单与剩余义务

本清单固定**已完成的数学组件与可恢复研究材料**，不是原始开放问题的完成声明。
原题仍为任意四组六维复完整 MUB 不存在性及 N(6)=3；
已证、条件性工具、待验推导三类分开吸收，不以 Lean 代码数量或目录移动计创新。
具体源版本、执行输出、独立审阅及合并状态只登记在 [PR603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603)。
冻结合同保持 [603](card.md) 与 [631](contracts/pr631.md) 两编号域；
当前数学关系仍由唯一 [proof-plan](proof-plan.md) 维护。

## 1. 数学成果与目录归属

| 吸收组 | 实际入口/代表结论 | 可验收的范围；不得扩张的终点 |
| --- | --- | --- |
| 完整模型、规范与无损代数转换 | `BasisColumnsBridge`、`ComplexHadamardLinear`；`four_bases_exist_iff_complete_bases`、`fourBasesExist_iff_linear132` | 全部原四基条件等价保留；132 是环境坐标数，可行域为空未证 |
| 精确三基与2012固定T0结果 | 2012 Paper 的 `threeBasesExist`、`canonicalUnextendibilityRestricted`、定量邻域与问题层 `MUB6CanonicalCylinder` | 下界、固定实例无任意共同无偏向量、两个局部柱；不是T1/完整分类或全局上界 |
| Sun指定源与有限域几何 | `MUB6DirectDomainEndpoint`；`large_domains_gram_gap`、small/large闭域表及真实相位表示 | large域Gram缺陷>1/7500，small>1/1200；全候选进入48域尚未证明 |
| 可靠区间与覆盖核 | `MUB6PolynomialBounds`、root-preserving系列 | 算法可靠性及带接受树/真实源条件的原题消费者；未生成全根接受证书 |
| 原全局 Stage C 的结构桥 | OpenAI Paper 的 `MUB6GlobalTwoCliques`；`no_four_of_ball_graphs` | 共享同一源、两不交O六团和36跨U边；全候选覆盖/保边/图排除仍是实际前提 |
| 融合的 seed/Stage A 几何 | `HadamardSeedExtraction`、`CompletionPhaseCellZBound`、`CompletionComparisonJointConsumer` | 同一完整H、seed、polar、四索引、z/L与范数界；完整seed覆盖和20×13 Jacobian仍待完成 |
| G58修订与精确中心证书 | `CompletionComparisonMidpointConsumer`、`CompletionVanishingSeedJoint` | 仅验当前v2强化前提与后继推导；历史v1缺口保持，不写成原样完成 |
| G32–G34 signed正宽区域 | `SignedSeedSourceCover`、`SignedSeedFiniteSourceCover`、`SignedSeedGridFreeCenters` | 实际非零位移、保真mixing筛查、八中心局部覆盖；G34只给真实下块<1/4，不给完整H相位Record或排除 |

上述问题专用接口保留在 `QuantumAlgorithm/OpenQuestions/MUB6/`；
论文专用结论保留 `QuantumAlgorithm/Papers/` 的原归属；
真正公共的 Foundational 接口不迁移。来源明确的成熟结果不得移走以绕过 metadata。
严格 Tests 在 `verification/Tests/`，保留既有正例、负例、边界和全binder消费者；
`MUB6AbsorptionRegression` 补足 G32/G33 通用完整输入输出绑定，不添加新数学终点。

## 2. 保留为研究材料，不计已证成果

- [完整矩阵半径草稿](routes/grid-free-full-matrix-draft.md)：保全无网格更强后继、同一见证/块拼接、相位转换与Fourier原型识别的具体义务；未证的<1/6与cycles<1/36不得作为前提使用。
- [历史复现材料：精确有限验算](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/experiments/no-grid-exact-checks.py)：原附件脚本的可运行副本，只认证明确有理比较、八中心的整数环Gram与置换恒等式，不是全连续覆盖或Lean验收。
- [原始研究附件](attachments/README.md)：旧603/631合同、源原件、试验和成功/失败输出保持；新增尾部归档保存G32–34草稿、日志与生成脚本，不包含依赖、编译缓存、凭据或私有对话。
- [来源审核与社区索引](sources/README.md)和原PR评论保留 OpenAI 主张/公开Lean范围/实际执行材料缺口的区分，不把材料缺失当作数学反例。
- [QSP Newton](../qsp-newton/README.md) 草稿只封存其已有内容，不计入本清单的MUB数学成果，不创建或启动另一个研究目标。

## 3. 验收必须分别完成的事项

源码归属和根可达、全部相关严格Tests及公理闭包、冻结类型/更正关系、
真实论文身份及逐标签受限覆盖、独立非作者范围审阅、最终干净组合的完整标准检查，
分别验收。已证辅助、local build、归档文件存在或模型审阅不能代替其他项。
三篇MUB论文的真实 `identity.qatlas_paper_id` 仍待注册表核验；用户于2026-10-12
明确许可这一**身份登记单项遗漏**先吸收。现行正式 metadata 保留原文身份、
真实受限coverage与 `qatlas_id_pending=true`，并由[精确例外表](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/metadata/paper-id-waivers.json)
限定三篇，不能填随机或借用ID；[历史复现材料：原待绑定附件](https://github.com/TMYTiMidlY/qatlas-lean-lib/blob/cc5e372a4b3a6ae2637143dd2990832b58fa1c2c/OPEN-QUESTIONS/mub6/attachments/PR603-metadata-pending.zip)
仅是历史草案，不取代实际登记。该许可不豁免其他源码/Lean/独立审阅/全库门禁。
入库后仍须获取真实ID、撤销例外；原问题未解不标 `complete`。

## 4. 入库与原题残余

按当前 [qatlas-absorb](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/skills/qatlas-absorb/SKILL.md) 和
[多来源集成](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/skills/qatlas-reviewer/references/batch-integration.md)执行：原PR清单合格后再做吸收集成，
保留全部源提交祖先关系；当前门禁未通过不能提前登记合并或LEDGER完成事实。
原始 `S4-OPEN-MUB6` 与8个工作unit保留已有依赖和未完成义务，
不因本清单吸收就填父complete、四基不存在性或整篇论文formalized。
完整seed覆盖、真实20×13 Jacobian/可靠余项、B保覆盖、C同源兼容性、
最终全域接受证书或另一条无条件代数上界，仍是接回原题的主体。
