import Lean.Util.CollectAxioms
import Lean.Util.Path
open Lean

private def readNames (path : String) : IO (Array Name) := do
  let raw ← IO.FS.readFile path
  return (raw.splitOn "\n" |>.filter (· != "") |>.map String.toName).toArray

private def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let [modulesFile, rootsFile] := args | throw (IO.userError "Expected module and theorem lists")
  initSearchPath (← findSysroot)
  let modules ← readNames modulesFile
  let roots ← readNames rootsFile
  if modules.isEmpty || roots.isEmpty then throw (IO.userError "Empty audit input")
  say s!"Loading {modules.size} modules without elaborator extensions."
  let env ← importModules (modules.map fun m => {module:=m}) {} (loadExts:=false)
  say "Module loading completed. Checking every root."
  for n in roots do
    unless (env.checked.get.find? n).isSome do
      throw (IO.userError s!"Missing audit root {n}")
  let mut state : CollectAxioms.State := {}
  for i in [:roots.size] do
    let n := roots[i]!
    let (_, next) := ((CollectAxioms.collect n).run env).run state
    state := next
    if i % 20 == 0 || i+1 == roots.size then
      say s!"Audited {i+1}/{roots.size}: {n}"
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"Unexpected axiom {a}")
  let kenv := env.checked.get
  let missingNames := state.visited.toList.filter fun n => !(kenv.find? n).isSome
  for n in missingNames do
    say s!"Unresolved transitive reference {n}"
  if !missingNames.isEmpty then
    let owners := state.visited.toList.filterMap fun n => do
      let c ← kenv.find? n
      let exprs := match c with
        | .defnInfo v => #[v.type, v.value]
        | .thmInfo v => #[v.type, v.value]
        | .opaqueInfo v => #[v.type, v.value]
        | _ => #[c.type]
      if exprs.any (fun e => e.getUsedConstants.any missingNames.contains) then some n else none
    for n in owners do
      say s!"Reference owner: {n}; module: {env.getModuleIdxFor? n |>.map (env.header.moduleNames[·]!)}"
    say s!"Recursive audit FAILED: {missingNames.length} unresolved transitive references"
    IO.Process.exit 1
  say s!"Recursive audit passed for {roots.size} roots. Axiom union {state.axioms}"
  -- All output is flushed by say. Avoid a costly teardown of the imported graph.
  IO.Process.exit 0
