[![Lean checks](https://github.com/emad-ii/physics/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/emad-ii/physics/actions/workflows/verify.yml)

First day of 2027,

A formalisation and reconstruction of mathematical physics.

Hypothesis: physics has one law, not suggestions, and it can be written in mathematics.

Worked out in Lean, the law is stated as a [single theorem] in [Challenge.lean](Challenge.lean#L513-L516) and proved in [Solution.lean](Solution.lean#L64-L68). It is the same in every system with [consistent premises](https://github.com/emad-ii/tfp).

Its consequences include [four dimensions], [gravity], [relativity], [electromagnetism], [quantum mechanics], [thermodynamics], the [Standard Model gauge group], [three families], etc. Pure Lean, no new axioms. Old friends [Newton], [Schwarzschild], [Schrödinger], [Dirac] and [Friedmann] are here too.

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in [Challenge.lean](Challenge.lean#L463-L467) are deliberate blanks. `Solution.lean` fills all seven.

The top row follows the [corollaries](Derivations/Corollaries.lean). [Preserving the matter kernel](Derivations/KernelSymmetry.lean#L123-L144) gives determinant one among thermal symmetries. The [applications](Limits/All.lean) state their hypotheses.

[![Map of the results with their Lean theorems and fields](map.png)](map.png)

[single theorem]: Solution.lean#L64-L67
[four dimensions]: Solution.lean#L26-L27
[gravity]: Solution.lean#L31-L39
[relativity]: Determination.lean#L135-L136
[electromagnetism]: Physics/Cascade/Maxwell.lean#L191-L193
[quantum mechanics]: Limits/Operators.lean#L84-L89
[thermodynamics]: Physics/Cascade/Consequences.lean#L159-L164
[Standard Model gauge group]: Derivations/ThermalGauge.lean#L296-L307
[three families]: Physics/Cascade/Kernel.lean#L67-L74
[Newton]: Limits.lean#L338-L344
[Schwarzschild]: Limits/Gravity.lean#L132-L140
[Schrödinger]: Limits.lean#L978-L984
[Dirac]: Limits/Dirac.lean#L188-L193
[Friedmann]: Limits/Gravity.lean#L80-L83
