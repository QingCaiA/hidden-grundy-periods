# 固定胜负周期下的减法博弈：八步锐界与九步构造

**摘要**　普通单堆减法博弈中，假设胜负字从零起按 13 重复，完整 Sprague–Grundy 字的最小正尾周期 $p$ 也从零成立。若不同步长至多八个，实际最大步 $M\ge8$，则 $p\le3M-1$，无穷多个 $M$ 可以取等。若固定整条最小纯周期为 13 的胜负字，要求 $p$ 随 $M$ 至少指数增长，则所需最少步数落在 $[9,39]$。另有九步族使 $p/M$ 趋近 5，且删任一步都不能同时保留败位字和纯周期性。九步能否达到指数增长仍未解决。

正文给出证明路线及关键推导。[完整 Lean 证明](proof/NineResult.lean)与[中间区域的证明](proof/Collision9.lean)连同全部所需引理附在本目录中。通用八步界用到较长的分类，正文以可核查的形式化证明为准。

## 1　初态、周期和量词

给定非空有限集合 $S\subset\mathbb Z_{>0}$，在堆大小 $i$ 时可减去 $s\in S$ 且 $s\le i$。不能走的一方输。令

$$
g(i)=\operatorname{mex}\{g(i-s):s\in S,\ s\le i\},
\qquad W(i)=[g(i)=0].
$$

mex 是最小缺失非负整数。因此 $g(0)=0$，没有外加初始字。记 $M=\max S$。若 $d>0$，并且 $f(i+d)=f(i)$ 对全部 $i\ge N$ 成立，则称 $d$ 为尾周期。可取 $N=0$ 时称为纯周期。本文的 $p$ 在 $g$ 的**全部**正尾周期中取最小。长度 $M$ 的完整窗口决定后继，且值域至多为 $0,\ldots,|S|$，所以尾周期存在。

若有一个纯周期 $P$，任何尾周期 $d$ 都从零成立。把 $i,i+d$ 同时向后移动足够多份 $P$ 即得。用带余除法，将任一尾周期写成最小尾周期的倍数与余数之和，可知正余数会给出更小尾周期。于是最小尾周期整除每个尾周期。参见[基础定义](proof/PureGame/Basic.lean)和[周期引理](proof/Spectrum.lean)。

称固定的 $W,K,c$ 可行，若 $W$ 的最小尾周期为 13 且自零成立，$K,c$ 为正整数，对任意自然数 $N$ 都存在恰含 $K$ 个不同步长的 $S$，满足

$$
M\ge N,\qquad [g(i)=0]=W(i),\quad g(i+p)=g(i)\quad(i\ge0),
\qquad 2^M\le p^c.
$$

这里 $p$ 仍为最小尾周期。[精确定义](proof/Growth.lean)中的 Delay.Hides 保留了这一量词顺序。

## 2　八步的尖锐上界

**定理 1**　若 $|S|\le8$，$m\ge8$ 是步长上界，$W$ 有纯周期 13，$p$ 是 $g$ 的纯周期，则 $p\le3m$。若 $m=M$，则 $p\le3M-1$。

**证明。** 反设 $p>3m$，则 $p>\max(13,2m+8)$。按堆模 13 分列。若 $g$ 没有纯周期 13，[短步分类](proof/PureGame/Rigidity.lean)给出的败位只能是余数 $\{0,1,4\}$ 或 $\{0,1,7\}$。其原理是短步决定最初 13 格；所有步的剩余类均须避开两个败位的差。若还避开首行中所有同值格之差，则重复首行已给出完整解。首行已命中的较小值会随合法步向后复制，新增的跨行步不能命中原值。这同 $p>13$ 矛盾。

下表列出余下分类证明中用到的确切分支。各项都使用同一个游戏和普通初态，未替换参数或只核对有限个最大步。记 $T_j=\{2,3,5,8,j\}$。

| 分支 | 排除依据 |
|---|---|
| 败位余数含 4 | [fourSharp 与 reduce](proof/Result.lean)给出 $p\le\max(13,m+6)$ 或 $p+38\le2m$。 |
| $T_{10}\cup\{13a-4,13b+2,13(a+b)-4\}$，$a,b>0$ | [线性界](proof/Rotate.lean)与[精确值](proof/AlignedFamily.lean)给出 $p=26a$ 若 $2a\mid b$，否则 $p=13(2a+3b)$。两者都小于 $3m$。 |
| 其余情形 | [reduce](proof/Result.lean)和[narrow](proof/Joint.lean)保留三个带附加条件的[分支](proof/ReduceSix.lean)。前两支有 $T_{10}$、$13a-4$、$13r+2$ 及 $13b-4$ 或 $13b-2$。[noOne](proof/FirstStop.lean)与[noTwo](proof/CutTwo.lean)分别排除它们。 |
| 第三支 | 步表为 $T_{11}\cup\{13a-4,13r+4,13B+2\}$。由[第一次约束](proof/FiveLast.lean)、[第二次约束](proof/DlyResult.lean)和[eastEmpty](proof/Classify.lean)排除。 |

为说明最后一步的覆盖范围，令 $a,r,B>0$，$L=a+r$，$J=L+1$，$u=B\bmod J$。[classification](proof/Classify.lean)给出该表所有可能的最小纯周期。

- 若 $B+1=L$，或 $r<a$ 且 $u=L-1$，则 $p=13(B+1)$。
- 若 $r=a\ge2,\ B=1$，或 $2\le r<a,\ B>1,\ u=1$，或 $2\le a<r,\ B=2r+2$，或 $3\le a<r,\ B=2r+3$，则 $p=13(B+J)$。
- 其余参数没有纯周期。证明分别以[首行不能复现](proof/EastCut.lean)、[相邻块的排除](proof/EastEnd.lean)及[两格同值却相差一个合法步](proof/Collision.lean)处理剩余可能。单独检查两个给定的平移不能保证穷尽性。

因此 $p\le3m$。若 $p=3M$，则 $p>13$，上述两种败位字的相邻败位对都只从余数 0 开始，故 $13\mid p$，进而 $13\mid M$。实际步 $M$ 会把两个败位相连，矛盾。完整论证对应 [pointwise 与 strict](proof/NineResult.lean)。

**取等。** 在第二行令 $a=1,\ b=2t+1,\ t\ge0$，则 $M=26t+22$，$p=13(2+3b)=3M-1$。这给出无穷多个取等实例，参见同文件的 attained。

**推论。** 若 $K\le8$，固定 $c$ 时 $(3M-1)^c<2^M$ 对充分大的 $M$ 成立。故可行的 $K$ 至少为 9。结合[先前公开的 39 步构造](https://zenodo.org/records/25795933)，在所有允许的固定 $W,c$ 中取最小步数，得到 $9\le K_{\min}\le39$。附带的 [Cls.nine](proof/Classify.lean) 与 [EightCheck.z7Bounds](proof/EightCheck.lean) 分别证明这两个方向。

## 3　九步例子与无限族

**定理 2**　对正整数 $n,k$，取

$$
S=T_{10}\cup\{13n-4,\ 13(n+k)-4,\ 26n+2,\ 13(2n+k)+2\}.
$$

败位恰为模 13 余 $0,1,7$ 的堆，最大步 $M=13(2n+k)+2$。当 $2k\le n$ 时，最小尾周期自零成立且

$$
p=13(10n+3k)=5M-26k-10>4M.
$$

任删一步后，原败位字和完整 SG 纯性不能同时成立。当 $n<2k<3n$ 时，原九步表没有任何完整 SG 纯周期。此处不对 $2k\ge3n$ 作分类主张。

**证明。** 按 $13i+j$ 分行列。每行依次为

$$
0,\ 0,\ 1,\ 1,\ 2,\ 2,\ X_i,\ 0,\ Y_i,\ 1,\ Z_i,\ 2,\ D_i.
$$

四个变量都至少为 3。由[投影引理](proof/Projection9.lean)，每格按普通 mex 递推时，其余列不变，四个变量各自已命中 $0,1,2$。记 $m$ 为从 3 开始取缺失最小值，$a=n,b=n+k,r=2n,s=2n+k$。省略所有负下标，得到

$$
\begin{aligned}
X_i&=m(Z_{i-a},Z_{i-b}),\\
Y_i&=m(X_i,X_{i-r},X_{i-s},D_{i-a},D_{i-b}),\\
Z_i&=m(Y_i,Y_{i-r},Y_{i-s}),\\
D_i&=m(Z_i,Z_{i-r},Z_{i-s}).
\end{aligned}
$$

在第一种参数范围令 $e=k,\ f=n-k$，用下表表示每行的四元组。

| 字母 | A | B | C | D | E | F | G | H | I |
|---|---|---|---|---|---|---|---|---|---|
| $XYZD$ | 3434 | 4343 | 5634 | 5656 | 4345 | 5343 | 3456 | 5653 | 4565 |

一份行周期为

$$
A^n B^n C^e A^f D^e B^f E^e A^n
F^e B^f D^e A^f G^e B^n A^n H^e B^f I^e .
$$

总长 $Q=10n+3k$。把首 $s$ 行接在末尾，对 $Q+s$ 行核对上述普通递推。形式证明将每个段端点和各延迟后的端点写成 $u=n-2k,\ v=k$ 的齐次一次式，在 $u,v\ge0$ 上逐对核查所需弱序。端点重合时空段跳过。取 $u=v=1$ 即得到能代表全部非空区间的 40 个位置。有关[端点比较](proof/Sampler9.lean)、[行字](proof/Ribbon9.lean)和[逐格代入](proof/FamilyStep9.lean)均有证明。状态在相隔 $Q$ 行后相同，最大行延迟为 $s$，所以从零重复。任一尾周期都可拉回零点，且由败位对可知是 13 的倍数。$Y=5$ 恰好出现在一段正长的 I 上，圆周上只有一个入口，故最小行周期为 $Q$。[family](proof/Slope9.lean)给出以堆为单位的结论。

若删除五个固定步之一，分别考虑堆 $2,4,6,8,11$ 到败位的必要步。若删除一个余 9 的步，剩下的该类延迟为 $a'=n$ 或 $n+k$。纯性迫使行字按 $A^{a'}B^{a'}$ 交替，其他步必须保持相隔一步的两格异值，故 $2a'\mid2n+k$，两种选择均不成立。若删去一个长的余 2 步，则两个余 9 步的延迟是 $n,n+k$，余下长的余 2 步延迟至少为 $2n$。两色行字在该步能修正冲突前已被第二个余 9 步破坏，具体见 [oneWing 和 noParent](proof/NoParent9.lean)。此论证允许删步后改变 SG 字和周期。

中间区域只需看四列取 3 的指示。把它们依次记作 $x,y,z,w$。对足够大的 $i$，下列六项不可能同时成立。

$$
z_{i+r-k},\quad y_{i+r},\quad w_{i+r},\quad z_{i+s},\quad z_{i+k},\quad w_{i+s-a}.
$$

由四式，六项排除 $y_{i-k},x_i,x_{i-k},z_i,y_i,y_{i-r},z_{i-a}$。故 $y_{i-s}$ 和 $z_{i-b}$ 真，$x_{i-s}$ 和 $w_{i-b}$ 假。若 $z_{i-s-b}$ 真，则 $x_{i-s-k},w_{i-b-k}$ 都假，故 $y_{i-k}$ 真。否则 $z_{i-s-a}$ 真，$x_{i-r},w_{i-a}$ 都假，故 $y_i$ 真。两种情况都矛盾。若有纯周期，取足够大的纯行移 $H$，令 $j=\max(0,2k-2n),\ i=j+H-k$。六项移回普通开头分别成为

$$
z_{j+r-2k},\quad y_{j+r-k},\quad w_{j+r-k},\quad z_{j+r},\quad z_j,\quad w_{j+r-a}.
$$

当 $n<2k<3n$ 时，第一、第五项在 $[0,n)$，第二、三、六项在 $[n,2n)$，各自真。又 $j<n,\ j<k$，$x_j$ 阻止 $y_{j+r}$，$y_j$ 假，故第四项也真。矛盾。参见[初段](proof/StripGap.lean)及[middle](proof/Collision9.lean)。

取 $n=2,k=1$ 得 $S=\{2,3,5,8,10,22,35,54,67\}$，$M=67,\ p=299$。删掉 $22,35,54,67$ 后的最小尾周期分别是 $312,286,65,169$，最早起点分别为 $191,204,22,33$。固定 $k$ 而令 $n$ 增大时，$p/M$ 趋近 5。这个族仍是线性增长，不能给出指数见证。

## 4　文献定位与复验

- [Lomič，Taking and Breaking Games，定理 4.4](https://www.itspy.cz/wp-content/uploads/2019/10/49_prace.pdf#page=108)已研究周期分离与任意倍率，包括无限步集的例子。[Manabe](https://arxiv.org/abs/2609.05358)讨论三步纯周期分类。[Low，定理 1.1](https://arxiv.org/abs/2612.36820)在至多三步时证明两个最小尾周期相等。
- [Miklós 与 Post](https://link.springer.com/article/10.1007/s00182-024-00911-5)的超多项式结果允许改变初始种子。[Liang](https://zenodo.org/records/24786705)的指数构造让胜负周期本身增长。[Zhang](https://www.sciencedirect.com/science/article/pii/S0304397523006631)在固定基础表上改变一个步长。[Liu](https://arxiv.org/abs/2612.40476)的等价表示保持每一堆的完整 SG 值。
- [先前的纯周期阈值](https://zenodo.org/records/25748777)及[七步上界与 39 步构造](https://zenodo.org/records/25795933)给出本题的背景。后者给出的最少步数范围为 8 至 39。本文将下界提高至 9，沿用其上界。

本目录含全部形式证明源码，依赖 Lean 4.36.0 自带标准库。将该版本的 lean 放在可执行搜索路径中，或用 --lean 指定其绝对路径。另需 Python 3.11 或更新版本。运行

~~~text
python -B -X utf8 examples.py
python -B -X utf8 build_proof.py -j 2
~~~

第一条从空堆逐项计算，以完整窗口第一次重复确定最早起点与最小尾周期，覆盖 21 个八步、100 个九步实例和示例的九种单步删除。第二条在空临时目录编译全部 162 个模块，打印主要定理及所用公理。可选 --fresh 调用同一发行版的 leanchecker。形式证明使用的标准公理为 propext、Classical.choice 和 Quot.sound。有限例子供复算，通用结论由证明给出。
