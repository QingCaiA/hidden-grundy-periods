# How many moves can hide an exponential Grundy period behind a least outcome period of 13?

最小纯胜负周期为 13 时，隐藏从堆零起成立的指数级 SG 周期需要至少 8 步，39 步足够

For ordinary normal-play subtraction from one heap, fix the entire outcome word with least period 13. Require the least eventual Sprague–Grundy period p to hold from heap zero and to satisfy 2^M ≤ p^c along a family with unbounded largest move M and fixed positive integers c and k, where k is the number of distinct positive moves. With at most seven moves we prove p ≤ max(13, 2M + 8). For losing residues 0, 1 and 7 modulo 13 and c = 12194, a family with 37 fixed moves and two moves varying together has M = 12194n − 3417 and p = 12194n · 2^n for n ≥ 2. Minimizing k over fixed outcome words of least period 13 gives a range of 8 to 39 moves. The exact minimum and the eight-move case remain open.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25748777)

Related questions include [period growth in subtraction games](https://arxiv.org/abs/2405.20054) and [minimal representations](https://arxiv.org/abs/2612.40476). The modules below are in development order. For the 39-move construction read Construction. For the last reduction of the eight-move case read Residual.

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|七步的紧上界|[正文](Seven/研究结论与证明.md)|[核验](Seven/验收与复现.md)|`python -B -X utf8 Checks/package.py`|
|39 步构造|[正文](Construction/研究结论与证明.md)|[核验](Construction/复验.md)|`python -B -X utf8 verify_package.py`|
|八步分类|[正文](Eight/研究结论与证明.md)|[核验](Eight/验收与复算.md)|`python -B -X utf8 Checks/package.py`|
|相位与回接|[正文](Phase/研究结论与证明.md)|[核验](Phase/验收与复算.md)|`python -B -X utf8 verify_logs.py` · `node check_cases.cjs 64`|
|剩余分支|[正文](Residual/研究结论与证明.md)|[核验](Residual/核验与边界.md)|`python -B -X utf8 verify.py` · `node recompute.cjs 52`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
