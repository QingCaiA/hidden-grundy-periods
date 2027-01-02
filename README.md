# Grundy periods in subtraction games with fixed outcomes

**[Lean supplement · Nine-move subtraction games with 13-periodic outcomes: Lean bounds on Grundy periods](NineMoveBounds/README.md)**

补齐两类败位结构下的尾周期界及九步指数限制。没有证明九步能实现指数增长。

Lean supplement to the earlier eight-move bound and nine-move construction. For ordinary subtraction games with at most nine positive moves bounded by M, a 13-periodic outcome from zero and least eventual Grundy period p, we prove restrictions on positive integers c with 2^M at most p^c. At M at least 6852, c is at least two and c at most four requires precisely the losing residues 0,1,7 modulo 13. Existence of a nine-move exponential family remains open here.

Research report and verification materials. AI systems assisted with research, writing and review. No claim of human peer review, end-to-end formalization or priority is made.


In normal play on one heap, the entire win/loss sequence can stay fixed while the Sprague–Grundy period grows exponentially with the largest move. The base construction has Grundy onset nine. For periods valid from heap zero and a fixed outcome word of least period 13, the minimum number of distinct moves across such families lies between **9 and 39**. Whether nine suffice is open.

**固定胜负序列下的 Grundy 周期**　在单堆正常玩法中，整条胜负序列可以保持不变，而 Grundy 周期随最大步长指数增长。基础构造的周期起点是堆大小 9。若要求 Grundy 周期从零起成立，并固定一条最小纯周期为 13 的胜负序列，在所有这样的序列中，所需步长种数的最小值在 **9 到 39** 之间。九种步长能否实现指数增长仍未解决。

| Study · 专题 | Scope · 适用范围 |
| --- | --- |
| [Onset at nine · 起点为 9](#base-results) | One family uses 38 fixed moves and one varying move. Its least eventual Grundy period starts at heap nine.<br>一个构造族用 38 个固定步长和一个可变步长，Grundy 最小最终周期从堆大小 9 开始。 |
| [Move count · 步长数](MoveCounts/README.md) | With a fixed outcome word of least pure period 13, 39 moves suffice for exponential growth of a Grundy period valid from zero. The construction fixes 37 moves and varies two together.<br>固定最小纯周期为 13 的胜负字，已有 39 种步长的构造使从零起成立的 Grundy 周期指数增长。其中 37 种固定，两种一同变化。 |
| [Eight-move bound · 八步锐界](EightMoveBound/README.md) | With at most eight moves, largest move M ≥ 8 and both periods valid from zero, outcome period 13 implies p ≤ 3M − 1 for the least eventual Grundy period p. Equality holds for infinitely many M. A nine-move family has p/M → 5.<br>胜负周期为 13 且两个周期都从零起成立时，至多八种步长、最大步长 M ≥ 8 给出最小最终 Grundy 周期 p ≤ 3M − 1。无穷多个 M 可取等。另有九步族满足 p/M → 5。 |
| [Outcome period and value bound · 胜负周期与值上界](PurePeriods/README.md) | Under the report’s exponential growth condition with a fixed number of moves, the least achievable pure outcome period is 13. At 13 the optimal uniform upper bound on Grundy values is 5.<br>在报告规定的指数增长条件和固定步长个数下，最小可达纯胜负周期为 13。取该周期时，Grundy 值的最优统一上界为 5。 |

<details>
<summary>Study notes and verification · 研究说明与核验范围</summary>

## [A sharp eight-move Grundy period bound and a nine-move construction with fixed outcomes](EightMoveBound/README.md)

固定最小纯胜负周期 13，隐藏纯指数级 SG 周期至少需要九步。附八步锐界与九步线性族。

For ordinary subtraction games with pure outcome period 13 and a least eventual Grundy period p valid from zero, at most eight moves and largest move M ≥ 8 give p ≤ 3M − 1, attained infinitely often. This narrows the minimum move count for exponential growth to 9–39. A nine-move family has p/M tending to five. Nine-move exponential growth remains open.

Research software and technical report. AI systems assisted with research, drafting and review. No claim of priority or human peer review is made.

[Report, source and verification](EightMoveBound/README.md) · [Previous revision](https://github.com/QingCaiA/hidden-grundy-periods/tree/19103e793ea08dd613de869690c65a9bf4134e98)

## [Earlier move-count bounds for outcome period 13](MoveCounts/README.md)

早期界为 8 至 39 种步长。后续的八步锐界将下界提高到 9。

For ordinary normal-play subtraction from one heap, fix the entire outcome word with least period 13. Require the least eventual Sprague–Grundy period p to hold from heap zero and to satisfy 2^M ≤ p^c along a family with unbounded largest move M and fixed positive integers c and k, where k is the number of distinct positive moves. With at most seven moves we prove p ≤ max(13, 2M + 8). For losing residues 0, 1 and 7 modulo 13 and c = 12194, a family with 37 fixed moves and two moves varying together has M = 12194n − 3417 and p = 12194n · 2^n for n ≥ 2. This study gave the interval 8–39. The subsequent sharp bound for eight moves narrows it to 9–39. The exact minimum remains open.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](MoveCounts/README.md) · [Previous snapshot](https://github.com/QingCaiA/hidden-grundy-periods/tree/1b7e1bf17376248801230e0e3ff9d5749e647213)

---

## [Exponentially long Grundy periods starting at heap zero with a fixed outcome sequence](PurePeriods/README.md)

固定胜负序列下从零起的指数级 Grundy 周期，最小胜负周期 13 与最小可达统一值上界 5

Consider families of normal-play one-heap subtraction games with a fixed purely periodic outcome sequence, a fixed move count and a fixed integer c ≥ 1. Require arbitrarily large maximum moves M and a least eventual Grundy period p valid from heap zero with 2^M ≤ p^c. Across such families the minimum outcome period is 13. At period 13 the smallest uniform upper bound on Grundy values achievable by such a family is five. Lean proofs cover both minima. The height-five construction varies two moves and fixes the other 83. The minimum move count at period 13 remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](PurePeriods/README.md) · [Previous snapshot](https://github.com/QingCaiA/hidden-grundy-periods/tree/5df2c31fda6caaaf17a025fba1388c12053f125d)

</details>

## Base results

**固定胜负字的指数级 Grundy 周期与最早起点**

**Exponential Grundy periods behind a fixed outcome word**

QingCaiA · 2026-12-27 · 技术报告与可复核材料 / Technical report and verification materials

对 n≥2，普通游戏以 38 个固定步长加一个变步长实现相同的 13 周期胜负字，SG 最大值为 6，最小最终周期为 2496 n · 2ⁿ。首次永久重复始于堆 9，任意增大周期都不能更早。另给出前缀表示代价和一般传递式。

For a family of normal subtraction games with 38 fixed moves and one varying move, we identify all eventual shifts of the bounded Grundy word, including its exact onset. The outcome word stays fixed. We also prove resource bounds for reproducing specified prefixes.

## 阅读顺序

参见 [研究报告](S/研究报告.md) 与 [复现说明](S/验收与复现.md)。[总入口](S/JointProof/Joint.lean) 合并两套源定理。联合日志将个人目录下的解释器调用显示为 python，未改动数学声明或重放结果。

前缀下界以第 0 堆为首项。要求整个表示族时，除每个参数的强制步长前缀外，还需 n=2 的 27,313 项。

## 结论的适用范围

39 步下界针对特定前缀或整个指定表示族。仅固定周期长度的最少步数未定。没有确定源游戏自身的 SG 最早起点，未解决五步问题。

## 来源和相关工作

[源博弈](https://doi.org/10.5281/zenodo.25128189) · [周期编码](https://doi.org/10.5281/zenodo.25117381) · [固定步数指数先例](https://zenodo.org/records/24786705) · [可数与计算构造](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games)

## 复现与归属

此合辑按研究对象收录稿件、证明源码、锁定信息和历史检查记录。Lean 4.36.0。保留了各工程的隔离目录，重复依赖和声明不能累加为新成果。包含相同模块名的工程必须分开构建。依赖不随包分发，按各目录中的清单和说明准备。先按 UTF-8 读取文件，保持原有换行。若须指定工具目录，请把示例中的路径换为当地实际路径。带有原作者授权、归属和历史说明的文件按原样保留。历史说明内相对于旧仓库的链接应在相应旧版本查看。

在本目录运行 \`python -I -B -X utf8 verify_bundle.py\`，仅核对文件内容与目录清单。重新编译和内核检查须另按各工程说明执行。内层摘要随复现路径或文稿的更正重新生成，证明源码与源包逐字节一致。数学结论由各工程的实际声明限定。独立复查者应核对原文和形式声明是否对应。

本工作由 QingCaiA 发起和选择研究方向，OpenAI Codex 参与数学推导、程序、形式化及材料整理。材料经过 AI 辅助审读，未取得独立人类同行评议或全球优先权认证。原文件中的历史状态按其形成时间理解。各子目录已有的许可和归属按其原文适用，本合辑不为其余材料新增授权。
