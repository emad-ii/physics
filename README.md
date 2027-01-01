First day of 2027,\
The unique law of physics entailed by any system where you can make [a consistent inference](https://github.com/emad-ii/tfp) is stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean). Its [consequences](Determination.lean#L579-L651) include [four dimensions](Derivations/OneVacuum.lean#L271-L272), gravity, relativity, electromagnetism, quantum mechanics, thermodynamics, the Standard Model gauge group, three families, the temperature of the vacuum, etc. Pure Lean, no new axioms. Old friends [Newton](Limits.lean#L338-L344), [Schwarzschild](Derivations/Gravity.lean#L132-L140), [Schrödinger](Limits.lean#L978-L984), [Dirac](Derivations/Dirac.lean#L188-L193) and [Friedmann](Derivations/Gravity.lean#L80-L83) are here too.

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in `Challenge.lean` are deliberate blanks. `Solution.lean` fills all seven.

Cogito, ergo physics.
