import Lean
import Machine
import Machine.SailAgreement
import Fields
import Protocol

/-! # The audit's challenge: every claim of the spec, as a theorem without a proof

A claim is a constant `X` whose type is `Prop`: `def X : Prop := …`, without parameters. The loop below goes through
the files of `spec/` and the generated data, and states each claim as `theorem Claim.X : X`. It fails unless, for
every one of those files:
1. this file imports it, directly or through another file;
2. it imports only `spec/`, the generated data and the libraries of others: no proof, no tool of ours;
3. `config.json` names each of its claims.

`lake comparator` then checks that `Solution.lean` proves every theorem that `config.json` names, as stated here
(`audit-verify.sh`, which also lists what a reader trusts). -/

open Lean Elab Command

/-- The files our generators write for `spec/`: the two images. Checked like `spec/`. -/
def generatedData : Array Name := #[`Image, `ImageMop]

/-- The libraries of others that `spec/` may import: Lean's core library, Mathlib and the official Sail model. -/
def externalLibraries : Array Name := #[`Init, `Mathlib, `SailRV32]

run_cmd
  let config ← IO.ofExcept (Json.parse (include_str "config.json"))
  let named ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  -- every file of `spec/`, by its Lean name: `spec/Machine/Call.lean` is the module `Machine.Call`
  let specDir := (System.FilePath.mk (← getFileName)).parent.get! / ".." / "spec"
  let files := (← specDir.walkDir).filter (·.extension == some "lean")
  let modules := (← files.mapM (moduleNameOfFileName · specDir)) ++ generatedData
  let env ← getEnv  -- everything this file imports, directly or not
  for m in modules do
    -- 1. this file imports it
    let some i := env.getModuleIdx? m | throwError "Challenge.lean does not import {m}"
    let content := env.header.moduleData[i]!
    -- 2. what it imports itself
    for imp in content.imports do
      unless modules.contains imp.module || externalLibraries.contains imp.module.getRoot do
        throwError "{m} imports {imp.module}, which is not spec, generated data or a library of others"
    -- 3. its claims
    for X in content.constants do
      if X.type.isProp then
        let claim := `Claim ++ X.name
        unless named.contains claim.toString do throwError "config.json does not name {claim}"
        elabCommand (← `(theorem $(mkIdent claim) : $(mkCIdent X.name) := sorry))
