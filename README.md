First day of 2027,\
[The unique law of physics](CASCADE.md) entailed by any system where you can make [a consistent inference](https://github.com/emad-ii/tfp) is stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean). Its [consequences](Determination.lean#L685-L899) include [four dimensions](Derivations/OneVacuum.lean#L310-L311), gravity, relativity, electromagnetism, quantum mechanics, thermodynamics, the Standard Model gauge group, three families, the temperature of the vacuum, etc. Pure Lean, no new axioms. Old friends [Newton](Limits.lean#L372-L378), [Schwarzschild](Derivations/Gravity.lean#L150-L158), [Schrödinger](Limits.lean#L1050-L1056), [Dirac](Derivations/Dirac.lean#L205-L210) and [Friedmann](Derivations/Gravity.lean#L93-L96) are here too.

[The six comparisons](Derivations/ComparisonCascade.lean) give the same runs as [the entailment equations](Determination.lean). [Universality](Derivations/Universality.lean) proves what each comparison fixes when its predecessors are known. [Cascade](Cascade.lean) connects those runs to the standalone models and states which comparisons are necessary for uniqueness. See the [derived equations](Derivations.lean), [subject index](Derivations/README.md), [limits](Limits.lean) and [reflection results](Reflection/Consolidation.lean).

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in `Challenge.lean` are deliberate blanks. `Solution.lean` fills all seven.

Cogito, ergo physics.
