# Repository map

| Path | Contents |
| --- | --- |
| [Formulation.lean](Formulation.lean) | Definitions for the standalone statement |
| [Challenge.lean](Challenge.lean) · [Solution.lean](Solution.lean) | Seven standalone statements and their proofs, ending with `Physics.oneLaw` |
| [Cascade.lean](Cascade.lean) | Model equivalence, `Physics.equationsFromModel` and the scope of uniqueness |
| [ComparisonCascade](Derivations/ComparisonCascade.lean) · [Universality](Derivations/Universality.lean) | Equivalence of runs, local determination and exact readers |
| [Bridge/](Bridge/) | Maps between the two formulations |
| [Physics/](Physics/) | Definitions and proofs by subject |
| [Determination.lean](Determination.lean) | `Entailment.step`, `Entailment.run`, `Result` and `Physics.determination` |
| [Derivations.lean](Derivations.lean) · [Derivations/](Derivations/) | Consequences and subject index |
| [Limits.lean](Limits.lean) | Limits and scaling |
| [Reflection/](Reflection/) | Reflections, weights and occupation patterns |
| [CASCADE.md](CASCADE.md) · [docs/](docs/) | Diagram, proof references and worked examples |
| [Checks.lean](Checks.lean) · [Replay.lean](Replay.lean) | Statement checks, dependency analysis and kernel replay |
| [lakefile.lean](lakefile.lean) · [lean-toolchain](lean-toolchain) · [lake-manifest.json](lake-manifest.json) | Build targets, Lean version and dependencies |

| Lake target | Command |
| --- | --- |
| Challenge headers and imports | `lake run checkChallenge` |
| Full verification | `lake run verify` |
| Module example with dependencies | `lake build +Derivations.Entries:olean` |
