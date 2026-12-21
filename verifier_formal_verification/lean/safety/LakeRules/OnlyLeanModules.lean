import LakeRules.Common
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof
import Image
import ImageMop
import ExpectedOutputs

/-! # Rule: every module of ours is a `module`, unless one of its imports is not

Every module of ours (`ourModules`) uses Lean's module system (it starts with `module`) unless one of its imports does
not: the generated Sail model and lean-sail do not, nor what imports them.
`lake comparator` (`independent-verify.sh`) does not check this.

This file imports every module of the spec, the proofs, the images and the expected outputs, so it sees all of them.
-/

namespace Trust
open Lean Elab Command

elab "#only_lean_modules" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut errs : Array String := #[]
  let isMod : Std.HashMap Name Bool :=
    (List.range mods.size).foldl (fun s i => s.insert mods[i]! env.header.moduleData[i]!.isModule) {}
  let mut nonModules : Nat := 0
  for i in [:mods.size] do
    let m := mods[i]!
    unless inList m ourModules && !env.header.moduleData[i]!.isModule do continue
    nonModules := nonModules + 1
    if env.header.moduleData[i]!.imports.all (fun imp => isMod.getD imp.module false) then
      errs := errs.push s!"OnlyLeanModules: {m} is not a `module`, but all its imports are"
  unless errs.isEmpty do
    throwError m!"{String.intercalate "\n" errs.toList}"
  logInfo m!"LakeRules: OnlyLeanModules: OK ({nonModules} non-module files, each with an import that is not a module)"

#only_lean_modules

end Trust
