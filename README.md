First day of 2027,\
The unique law of physics entailed by any system where you can make [a consistent inference](https://github.com/emad-ii/tfp) is stated in [`Challenge.lean`](Challenge.lean#L664-L667) and proved in [`Solution.lean`](Solution.lean#L60-L64). Its [consequences](Cascade.lean#L211-L229) include [four dimensions](Derivations/OneVacuum.lean#L271-L273), gravity, relativity, electromagnetism, quantum mechanics, thermodynamics, the [Standard Model gauge group](Derivations/BeforeProjection.lean#L435-L448), [three families](Physics/Cascade/Occupation.lean#L659-L667), the [temperature of the vacuum](Physics/Cascade/FreeFall.lean#L428-L435), etc. Pure Lean, no new axioms. Old friends [Newton](Limits.lean#L338-L344), [Schwarzschild](Derivations/Gravity.lean#L132-L140), [Schrödinger](Limits.lean#L978-L984), [Dirac](Derivations/Dirac.lean#L188-L193) and [Friedmann](Derivations/Gravity.lean#L80-L84) are here too.

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in `Challenge.lean` are deliberate blanks. [`Solution.lean`](Solution.lean) fills all seven.

Cogito, ergo physics.
