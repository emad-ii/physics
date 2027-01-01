import Lake
import Lean.Elab.Import
open Lake DSL

package Physics where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib Physics where
  globs := #[.submodules `Physics]

@[default_target] lean_lib Determination
@[default_target] lean_lib Limits
@[default_target] lean_lib Derivations where
  globs := #[.one `Derivations, .submodules `Derivations]
@[default_target] lean_lib Reflection where
  globs := #[.submodules `Reflection]
lean_lib Formulation
lean_lib Challenge
lean_lib Bridge where
  globs := #[.submodules `Bridge]
@[default_target] lean_lib Solution
@[default_target] lean_lib Cascade

/-- Parse every proof header and exclude challenge placeholders and tooling imports. -/
private def proofImports : IO (Array String) := do
  let mut names : Array String := #[]
  let (challengeImports,_,challengeMsgs) ← Lean.Elab.parseImports (← IO.FS.readFile "Challenge.lean") (some "Challenge.lean")
  if challengeMsgs.hasErrors then throw <| IO.userError "Malformed challenge import header"
  for i in challengeImports do
    unless i.module == `Init || (`Mathlib).isPrefixOf i.module do
      throw <| IO.userError s!"Non-Mathlib import in Challenge: {i.module}"
  let roots := #["Formulation", "Solution", "Cascade", "Determination", "Limits", "Derivations"]
  let files := (← System.FilePath.walkDir "Physics") ++ (← System.FilePath.walkDir "Bridge") ++
    (← System.FilePath.walkDir "Derivations") ++ (← System.FilePath.walkDir "Reflection") ++
    roots.map (fun name => System.FilePath.mk (name ++ ".lean"))
  for f in files do
    if f.extension != some "lean" then continue
    let (imports,_,msgs) ← Lean.Elab.parseImports (← IO.FS.readFile f) (some f.toString)
    if msgs.hasErrors then throw <| IO.userError s!"Malformed import header in {f}"
    for i in imports do
      if (`Challenge).isPrefixOf i.module then
        throw <| IO.userError s!"Challenge import in proof source {f}"
      if (`Lean).isPrefixOf i.module || (`Lake).isPrefixOf i.module then
        throw <| IO.userError s!"Tooling import in {f}"
      if (`Mathlib).isPrefixOf i.module && !names.contains i.module.toString then
        names := names.push i.module.toString
  if names.isEmpty then throw <| IO.userError "No Mathlib imports"
  return names.qsort (· < ·)

private def statements (src : String) : IO (Array String) := do
  let [_,body] := src.splitOn "\nnamespace Physics\n" | throw <| IO.userError "Expected namespace Physics"
  let mut headers := #[]
  for decl in (body.splitOn "\ntheorem ").tail do
    let header :: _ :: _ := decl.splitOn " := by\n" | throw <| IO.userError "Malformed challenge theorem"
    headers := headers.push header
  return headers

private def checkSources : IO (Array String) := do
  let challenge ← IO.FS.readFile "Challenge.lean"
  let formulation ← IO.FS.readFile "Formulation.lean"
  unless challenge.startsWith (formulation ++ "\nnamespace Physics\n") do
    throw <| IO.userError "Challenge.lean must start with Formulation.lean"
  let headers ← statements challenge
  let names := headers.map fun h => "Physics." ++ (h.takeWhile (· != ' ')).toString
  let config ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile "comparator.json")
  unless !names.isEmpty && config == Lean.Json.mkObj [
      ("challenge_module", .str "Challenge"), ("solution_module", .str "Solution"),
      ("theorem_names", Lean.toJson names),
      ("permitted_axioms", Lean.toJson #["propext", "Quot.sound", "Classical.choice"])] do
    throw <| IO.userError "comparator.json must describe the challenge and its permitted axioms"
  unless headers == (← statements (← IO.FS.readFile "Solution.lean")) do
    throw <| IO.userError "Solution.lean and Challenge.lean must state the same theorems in order"
  discard proofImports
  return names

private def checkTypes (names : Array String) : IO Unit := do
  let (challenge,_) ← Lean.readModuleData ".lake/build/lib/lean/Challenge.olean"
  let (solution,_) ← Lean.readModuleData ".lake/build/lib/lean/Solution.olean"
  for name in names do
    let some a := challenge.constants.find? (·.name == name.toName)
      | throw <| IO.userError s!"Missing challenge {name}"
    let some b := solution.constants.find? (·.name == name.toName)
      | throw <| IO.userError s!"Missing solution {name}"
    unless a.levelParams == b.levelParams && a.type.equal b.type do
      throw <| IO.userError s!"Different compiled types for {name}"

script checkChallenge do
  let names ← checkSources
  IO.println s!"Checked {names.size} challenge statements and proof imports"
  return 0

/-- Optional first-run acceleration with the official Mathlib cache. -/
script cacheDeps do
  let names ← proofImports
  IO.println s!"Preparing {names.size} direct Mathlib imports"
  let child ← IO.Process.spawn {cmd := "lake", args := #["exe", "cache", "get"] ++ names}
  child.wait

/-- Compare the seven challenge types, check the public API and replay all proof modules. -/
script verify do
  let names ← checkSources
  for args in #[
      #["--rehash", "build", "+Challenge:olean"],
      #["--rehash", "build", "+Solution:olean", "+Cascade:olean", "+Derivations:olean",
        "+Limits:olean", "+Reflection.Consolidation:olean"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "Checks.lean"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean"]] do
    let child ← IO.Process.spawn {cmd := "lake", args}
    let code ← child.wait
    if code != 0 then return code
    if args.contains "+Solution:olean" then checkTypes names
  return 0
