from pathlib import Path
import subprocess,json
head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
base='https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-open-question'
control={'state':'working','head':head,'research_scope':{'question':'mub6','units':['S4-OPEN-MUB6'],'coverage':'partial','evidence_kind':'mixed','contract_commit':'e99eb56dd23cf30a880251f839b6c9df7b3bdb47'}}
body=f"""任务状态：进行中（working）
<!-- qatlas-task {json.dumps(control,ensure_ascii=False)} -->

## MUB6 研究接续

| 字段 | 内容 |
| --- | --- |
| 问题 | [六维复空间中四组 MUB 的存在性与完整排除证书]({base}/src/commit/{head}/questions/mub6.md)，主单元 `S4-OPEN-MUB6`。终点是无需输入证书参数的任意完整复正交基最大数定理。 |
| 贡献范围 | 基线 `e51c097aff9f8287e97c7c317ec77cdb2dac702b`，研究提交 `{head}`。保留 [#1766]({base}/pulls/1766) 的全部 Git 历史和原合同，在已合入的四项成果上继续首球几何、Tao 例外与全域覆盖。 |
| 材料与验证 | [数学快照]({base}/src/commit/{head}/pursuits/mub6/proof-plan.md#kernel-atlas) · [原始发布物、复核与实际证书参数]({base}/src/commit/{head}/pursuits/mub6/sources/no-four-mubs/README.md) · [首球整数独立复算]({base}/src/commit/{head}/pursuits/mub6/experiments/check_first_cubic_identity.py)。 |
| 评价入口 | 当前完整合同尚待独立评价。先前首球阶段的 [#1798]({base}/pulls/1798) 只适用于其记录的被评版本。 |

## 已纳入主线

| PR | 内容 | 独立具名验证 |
| --- | --- | --- |
| [#1933]({base}/pulls/1933) | Tao 筛 12 等分层实际物理分类 | [#20230]({base}/actions/runs/20230) |
| [#1943]({base}/pulls/1943) | 2,775 个坐标框架，切向全表整数重算及首十二个种子的内核分片 | [#20247]({base}/actions/runs/20247) |
| [#1944]({base}/pulls/1944) | 四个极端种子的八侧原中心有向根 | [#20266]({base}/actions/runs/20266) |
| [#1945]({base}/pulls/1945) | 首球 256 格的整椭球严格性及符号消费者 | [#20270]({base}/actions/runs/20270) |

## 本研究分支的进展

首球的 1,920 个实原始系数、1,344 个投影系数、算子范数上界 3、物理候选与同一方向三阶张量的等式，以及扰动后的上界 3143/1000，已用原生 Lean 4.35 具名构建核验。对实际中心行正交、逐项单位模和指定的两侧根管，径向 Taylor 界也已具名核验。独立整数复算通过 256 个方向的 5,376 项比较。研究分支承担的整题为 partial。其余图块、连续配置到阶段 C 标签的覆盖、球间转移及 Tao 更细层仍各有待补实例。

按用户要求，本分支另以独立提交更新 [qatlas-pursue]({base}/src/commit/{head}/skills/qatlas-pursue/SKILL.md)，同一作者在同题的后续工作默认追加到自己的开放研究 PR。首球与全域后续工作统一在本 PR 接续。
"""
Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202/new-pursuit-body.md').write_text(body)
