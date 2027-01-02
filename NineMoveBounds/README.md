# Nine moves, a 13-periodic outcome, and bounds on Grundy periods

QingCaiA · Lean 4 supplement to [the eight-move bound and nine-move construction](https://doi.org/10.5281/zenodo.25858649)

**九步减法博弈的指数限制。** 对普通单堆减法博弈，胜负字从零开始有平移 13，完整 SG 字可以有非空前段。下面的定理给出指数增长所需的条件。九步指数族是否存在仍未解决。

## What is checked

Let $X$ be a list of at most nine positive moves bounded by an integer $M$. Let $g$ be the full normal-play Sprague–Grundy sequence starting at heap zero, and let $p$ be its **least positive eventual period**. Suppose that the indicator of $g(n)=0$ has period 13 from zero. Write $Z_i$ for the condition that the losing residues modulo 13 are exactly $0,1,i$.

[PhaseCount.exponentCut](UniversalNine.lean) proves that if $M\ge6852$ and a positive integer $c$ satisfies $2^M\le p^c$, then

* $c\ge2$. If $c\le4$, the pattern must be $Z_7$.
* Under $Z_4$ one has $c\ge5$. Equality requires at least three distinct moves of the form $13d+6$ and at most two of the form $13a-6$, with $d\ge0$ and $a>0$.

This is a restriction on possible growth. The proof does not construct an exponential family with nine moves. The earlier release gives a linear nine-move family and a sharp bound at eight moves under its stated purity assumptions.

With $L=\lceil M/13\rceil$ the following statements also hold.

| Pattern and extra assumptions | Upper bound for $p$ | Source |
|---|---|---|
| $Z_7$, at most nine moves | $13\cdot2401^L$ | [nineSeven](SevenCount.lean) |
| $Z_4$, at most two distinct forward moves $13d+6$ | $13\cdot6^L$ | [frontTwo](FourResult.lean) |
| $Z_4$, at most two distinct backward moves $13a-6$ | $13\cdot7^L$ | [backTwo](FourResult.lean) |

The last two rows have no bound on the total number of moves. The first row implies $c\ge2$ already at $M\ge209$ under the same growth test. The proof encodes active residues in consecutive 13-position blocks and reconstructs a genuine period of the full sequence from repeated block codes. [FourRoute](FourRoute.lean) gives the local reconstruction and [FourWindow](FourWindow.lean) connects codes to periods. [NineSides](NineSides.lean) uses the move budget to force a direction with at most two lags. The separate state-count theorem in [Phase](Phase.lean) assumes purity of its output.

## Reproduction

Use Python 3.10 or later and the official Lean 4.36.0 distribution, commit 611c117bfaf7. This project uses Init and Std. Pass the directory containing lean and leanchecker.

~~~text
python -B -X utf8 verify.py /path/to/lean-4.36.0/bin
~~~

[verify.py](verify.py) compiles the 13 mathematical modules in a temporary directory. It checks theorem dependencies, replays the declarations with [Replay.lean](Replay.lean), reports axioms, and invokes leanchecker with the fresh option. The release check replayed 518 declarations including auxiliary declarations. The only transitive axioms reported were propext, Classical.choice and Quot.sound. This run used a prebuilt Lean toolchain. It does not constitute a rebuild of Lean or human peer review.

For related work on changing initial conditions, see [Miklós and Post](https://doi.org/10.1007/s00182-024-00911-5). The sequence here always uses the ordinary mex rule from zero.


The forward class uses $d\ge0$, including move 6. The backward class uses $a\ge1$, including move 7. The two directions count distinct move sizes. An assumption on one class alone leaves the size of the opposite class unrestricted in the corresponding two-lag bound. The results impose necessary conditions only, including when $c=5$.


[Recorded verification output](Verification.txt)


## Scope and reuse

QingCaiA · Research and verification materials. AI systems assisted with research, preparation and review. This release carries no claim of human peer review or priority. Only the statements identified in the verification guides are claimed as formalized.

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing code licence notices continue to apply.
