# Repository map

| Path | Contents |
| --- | --- |
| [Formulation.lean](Formulation.lean) | The terms of the standalone statement, using only Mathlib |
| [Solution.lean](Solution.lean) | `Physics.oneLaw` |
| [Bridge/](Bridge/) | Maps between the two formulations |
| [Physics/](Physics/) | Proofs by subject, built on Mathlib |
| [Determination.lean](Determination.lean) | `Entailment.step`, `Entailment.run`, `Result` and `Physics.determination` |
| [Derivations.lean](Derivations.lean) · [Derivations/](Derivations/) | Consequences and subject index |
| [Limits.lean](Limits.lean) | Limits and scaling |
| [Reflection/](Reflection/) | Reflections, weights and occupation patterns |
| [CASCADE.md](CASCADE.md) · [docs/](docs/) | Diagram, proof references and worked examples |
| [Checks.lean](Checks.lean) · [Replay.lean](Replay.lean) | Statement checks, dependency analysis and kernel replay |
| [lakefile.lean](lakefile.lean) · [lean-toolchain](lean-toolchain) · [lake-manifest.json](lake-manifest.json) | Build targets, Lean version and dependencies |

| Lake target | Command |
| --- | --- |
| Full verification | `lake run verify` |
| Module example with dependencies | `lake build +Derivations.Entries:olean` |
