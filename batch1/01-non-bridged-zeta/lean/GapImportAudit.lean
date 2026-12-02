import GoalStatementsV8
import Lean.Elab.Command

open Lean
set_option autoImplicit false

run_cmd
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  let prefixes := ["BrunTitchmarsh", "V5BTLadder", "PrimeCountingBTTransferV228", "Pass47RH"]
  for name in modules do
    if (name.splitOn ".").any (fun part => prefixes.any (fun banned => part.startsWith banned)) then
      throwError "Forbidden V8 goal dependency: {name}"
  Elab.Command.liftIO <| IO.FS.createDirAll "evidence"
  Elab.Command.liftIO <| IO.FS.writeFile "evidence/v8-goal-imports.json" (toJson modules).pretty
  logInfo m!"Checked {modules.size} imports of the V8 verification targets."
