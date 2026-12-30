# R16 × R35　胜负纯周期 13 的八步问题

**Z₄ 已完全排除，Z₇ 尚未判定。** 普通零堆正步减法博弈。固定胜负字、步数 8 和正整数 c，允许所有步长随实例变化，考察实际最大步 M 无界、最小最终 SG 周期 p 从零成立且 2ᴹ ≤ pᶜ 的族。

| 败位模 13 | 本节结果 |
|---|---|
| 0、1、4 | 至多八步时 p ≤ max(13, M+6, 2M−38)。超过前两项则判定精确周期，并有整除条件。该字至少需要九步 |
| 0、1、7 | 超过七步统一界的游戏缩至六种必要结构，其中四类须满足严格的首差顺序。是否能实现纯指数仍未解决 |
| 其余 | 由前作分类回到 SG 周期 13，不产生见证 |

1. [中文证明和剩余参数表](研究结论与证明.md) 给出全部结论、证明及有限反例。
2. [Lean 入口](Lean/Result.lean) 的 Oct.noFour、Oct.family、Oct.reduce、Oct.fourSharp 是主声明。前作的 Main 仍以原名保留。

4. [验收与复算](验收与复算.md) 给出复验命令。只核对已交付记录并复算有限实例时，在本目录运行 `python -B -X utf8 Checks/package.py`。



## 单表筛选

[screen.py](Checks/screen.py) 接受八个互异正步，输出例外分支、已证明的条件上界和有限窗口证书中的精确结果。row 的三个数是基底取 10 还是 11、u 的余数、v 的余数。筛选为 null 表示被六类条件排除，条件上界为 null 表示本程序没有给出额外上界。cutoff_reached 为 true 时不判定窗口周期。对两种例外以外的表只给出以胜负纯周期 13 为前提的结论。

~~~powershell
python -B -X utf8 .\Checks\screen.py 2 5 6 8 11 33 46 71
if ($LASTEXITCODE -ne 0) { throw 'Screening failed' }
python -B -X utf8 .\Checks\screen.py 2 3 5 8 9 10 15 22
if ($LASTEXITCODE -ne 0) { throw 'Screening failed' }
~~~
