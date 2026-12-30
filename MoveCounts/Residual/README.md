# R16 × R35 · T1 八步只剩第五行

本节从 Z7SIX 的三个余项出发，证明 OneLeft 和 TwoLeft 不可能。普通零堆、固定整字、同一个正整数 c、真实最大步及最小最终周期的定义均保持不变。全域最少步数仍为 8 至 39。

| 入口 | 可直接查到的内容 |
|---|---|
| [FifthMask.main](Lean/FiveLast.lean) | 八步原题与第五行强化余项等价 |
| [Residual.onlyFive、test](Lean/CutTwo.lean) | 三支缩至第五行，第二行纯性有限判定及精确周期 |
| [Residual.Narrow.impossible](Lean/TraceTwo.lean) | 第二行从末端差异向前回推 |
| [FirstMask.exactOne](Lean/FirstStop.lean) | 第一行只可能对齐及准确周期 |
| [FifthMask.mark、shortIff、gap](Lean/FiveBounds.lean) | 第五行最后三列、短平移条件及窗口 |
| [T1Cert.certify、origin](Lean/PeriodCert.lean) | 通用正步游戏的最小性、起点、循环字相容性 |
| [补充签名](Evidence/extra/entries.stdout) | 主要结论的完整 Lean 类型与公理 |
| [对照数据](Evidence/samples.json) | 逐堆复算统计及单例真因子失配 |

复核时可在本目录运行 `python -B -X utf8 verify.py`。从源码重编和网格复算见[核验说明](核验与边界.md)。本包仅供本地核对，
