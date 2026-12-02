import Lean.Util.CollectAxioms
import Lean.Util.Path

open Lean

private def readNames (path : String) : IO (Array Name) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n" |>.filter (· != "") |>.map String.toName).toArray

def main (args : List String) : IO UInt32 := do
  let [modulesFile, rootsFile] := args | throw (IO.userError "Expected module and root lists")
  initSearchPath (← findSysroot)
  let modules ← readNames modulesFile
  let roots ← readNames rootsFile
  if modules.isEmpty || roots.isEmpty then
    throw (IO.userError "Empty audit list")
  let env ← importModules (modules.map fun moduleName => {module := moduleName}) {} (loadExts := false)
  let checked := env.checked.get
  let mut state : CollectAxioms.State := {}
  for root in roots do
    unless (checked.find? root).isSome do
      throw (IO.userError s!"Missing root {root}")
    let (_, next) := ((CollectAxioms.collect root).run env).run state
    state := next
  for assumption in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains assumption do
      throw (IO.userError s!"Unexpected assumption {assumption}")
  IO.println s!"Lean CollectAxioms passed for {roots.size} roots. Axiom union {state.axioms}"
  (← IO.getStdout).flush
  -- Missing transitive names are independently checked by the ModuleData audit.
  IO.Process.exit 0
