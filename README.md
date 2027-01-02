First day of 2027,\
Physics draws conclusions from [consistent premises](https://github.com/emad-ii/tfp). Every system that does has the same [unique law]. This is the law of physics, stated in [Challenge.lean](Challenge.lean) and proved in [Solution.lean](Solution.lean).

Its consequences include [four dimensions], [gravity], [relativity], [electromagnetism], [quantum mechanics], [thermodynamics], the [Standard Model gauge group], [three families], the [temperature of the vacuum], etc. Pure Lean, no new axioms. Old friends [Newton], [Schwarzschild], [Schrödinger], [Dirac] and [Friedmann] are here too.

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in `Challenge.lean` are deliberate blanks. `Solution.lean` fills all seven.

Cogito, ergo physics.

[unique law]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Solution.lean#L64-L67
[four dimensions]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Solution.lean#L26-L27
[gravity]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Solution.lean#L31-L39
[relativity]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Determination.lean#L135-L136
[electromagnetism]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Physics/Cascade/Maxwell.lean#L191-L193
[quantum mechanics]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits/Operators.lean#L84-L89
[thermodynamics]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Physics/Cascade/Consequences.lean#L159-L164
[Standard Model gauge group]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Derivations/ThermalGauge.lean#L296-L307
[three families]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Physics/Cascade/Kernel.lean#L67-L74
[temperature of the vacuum]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Physics/Cascade/FreeFall.lean#L428-L429
[Newton]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits.lean#L338-L344
[Schwarzschild]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits/Gravity.lean#L132-L140
[Schrödinger]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits.lean#L978-L984
[Dirac]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits/Dirac.lean#L188-L193
[Friedmann]: https://github.com/emad-ii/physics/blob/963a01927b672411b564f89a43264238e93ed479/Limits/Gravity.lean#L80-L83
