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
@[default_target] lean_lib Derivations
@[default_target] lean_lib Reflection where
  globs := #[.submodules `Reflection]
lean_lib Formulation
lean_lib Challenge
lean_lib Bridge where
  globs := #[.submodules `Bridge]
@[default_target] lean_lib Solution

private def proofImports : IO (Array String) := do
  let mut names : Array String := #[]
  let (challengeImports,_,challengeMsgs) ← Lean.Elab.parseImports (← IO.FS.readFile "Challenge.lean") (some "Challenge.lean")
  if challengeMsgs.hasErrors then throw <| IO.userError "Malformed challenge import header"
  for i in challengeImports do
    unless i.module == `Init || (`Mathlib).isPrefixOf i.module do
      throw <| IO.userError s!"Non-Mathlib import in Challenge: {i.module}"
  let roots := #["Determination", "Limits", "Derivations", "Solution", "Formulation"]
  let files := (← System.FilePath.walkDir "Physics") ++ (← System.FilePath.walkDir "Bridge") ++
    (← System.FilePath.walkDir "Reflection") ++ (← System.FilePath.walkDir "Derivations") ++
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

script cacheDeps do
  let names ← proofImports
  IO.println s!"Preparing {names.size} direct Mathlib imports"
  let child ← IO.Process.spawn {cmd := "lake", args := #["exe", "cache", "get"] ++ names}
  child.wait

script verify do
  discard proofImports
  for args in #[
      #["--rehash", "build", "+Challenge:olean"],
      #["--rehash", "build", "+Solution:olean", "+Derivations:olean", "+Limits:olean",
        "+Reflection.Consolidation:olean"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "Checks.lean"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean"]] do
    let child ← IO.Process.spawn {cmd := "lake", args}
    let code ← child.wait
    if code != 0 then return code
  return 0
