# Exponentially long Grundy periods starting at heap zero with a fixed outcome sequence

固定胜负序列下从零起的指数级 Grundy 周期，最小胜负周期 13 与最小可达统一值上界 5

Consider families of normal-play one-heap subtraction games with a fixed purely periodic outcome sequence, a fixed move count and a fixed integer c ≥ 1. Require arbitrarily large maximum moves M and a least eventual Grundy period p valid from heap zero with 2^M ≤ p^c. Across such families the minimum outcome period is 13. At period 13 the smallest uniform upper bound on Grundy values achievable by such a family is five. Lean proofs cover both minima. The height-five construction varies two moves and fixes the other 83. The minimum move count at period 13 remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25681086)

## Reading guide

Read Pure first, then Height. Height settles two questions left open at the end of Pure, namely the best uniform bound at period 13 and the other possible losing pattern.

### 最小胜负周期

[Report](Pure/数学证明.md) · [Lean](Pure/Lean/Main.lean) · [Verification or companion evidence](Pure/验收与复算.md)

From `Pure/` with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 Checks/manifest.py
python -B -X utf8 Checks/check.py --through 2
~~~

### 最小高度与两类胜负字

[Report](Height/数学证明.md) · [Lean](Height/Lean/Main.lean) · [Verification or companion evidence](Height/验收与复算.md)

From `Height/` with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 Checks/check.py --through 2
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
