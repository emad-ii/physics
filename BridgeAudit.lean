import Lean
import Lean.Replay

/-! Run from the project root after building MeasurementBridge.lean.
Checks all safe declarations owned by the new module, including their
transitive dependencies. The optional --fresh pass checks the dependency
closure in the kernel starting from an empty environment. -/

open Lean

def extra (c : ConstantInfo) : NameSet :=
  match c with
  | .inductInfo i => .ofList (i.ctors ++ i.all)
  | .ctorInfo a => .ofList [a.induct]
  | .recInfo r => r.rules.foldl
      (fun xs b => (xs.insert b.ctor) ++ b.rhs.getUsedConstantsAsSet) (.ofList r.all)
  | _ => {}

def auditModule (m : Name) (fresh : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := m}] {} 0 (level := .private)
  if (env.getModuleIdx? `Challenge).isSome then throw <| IO.userError "challenge imported"
  let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing {m}"
  let mut work := []
  let mut generated := 0
  for c in env.header.moduleData[i.toNat]!.constants do
    if c.isUnsafe || c.isPartial then
      let some p := Compiler.isUnsafeRecName? c.name | throw <| IO.userError s!"unsafe {c.name}"
      let some (.defnInfo d) := env.find? p | throw <| IO.userError s!"no original {p}"
      unless d.safety == .safe && env.getModuleIdxFor? p == some i do
        throw <| IO.userError s!"bad generated companion {p}"
      generated := generated + 1
      continue
    if let .axiomInfo _ := c then throw <| IO.userError s!"new axiom {c.name}"
    if let .opaqueInfo _ := c then throw <| IO.userError s!"new opaque constant {c.name}"
    work := c.name :: work
  IO.println s!"{m}  {work.length} declarations, {generated} generated companions excluded"
  let mut visited : Std.HashMap Name ConstantInfo := {}
  let mut axioms := #[]
  let kernel := env.toKernelEnv
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if visited.contains n then continue
    let some c := kernel.find? n | throw <| IO.userError s!"missing dependency {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe dependency {n}"
    if let .axiomInfo _ := c then
      if !#[`propext,`Classical.choice,`Quot.sound].contains n then
        throw <| IO.userError s!"unapproved axiom {n}"
      axioms := axioms.push n
    visited := visited.insert n c
    for k in c.getUsedConstantsAsSet do work := k :: work
    for k in extra c do work := k :: work
  IO.println s!"{visited.size} declarations in dependency closure, axioms {axioms.qsort Name.lt}"
  (← IO.getStdout).flush
  if fresh then
    let clean ← mkEmptyEnvironment
    let checked ← clean.toKernelEnv.replay visited
    for (n,_) in visited do
      unless (checked.find? n).isSome do throw <| IO.userError s!"replay missing {n}"
    IO.println "Fresh replay passed"

def main (args : List String) : IO Unit :=
  auditModule ((args.find? fun s => !s.startsWith "-").getD "MeasurementBridge").toName
    (args.contains "--fresh")
