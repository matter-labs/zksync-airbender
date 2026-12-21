import SpecClaims
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof
import Image
import ImageMop
import ExpectedOutputs

/-! # Rule: `spec/` imports only spec modules and the trusted libraries

Every module of the spec (`specModules`) imports only modules of the spec and of the trusted libraries
(`trustedLibraries`, `SpecClaims.lean`).
`lake comparator` (`independent-verify.sh`) does not check this.

This file imports every module of the spec, the proofs, the images and the expected outputs, so it sees every spec
module, also one that only a proof imports. -/

namespace Trust
open Lean Elab Command

elab "#only_trusted_imports" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut errs : Array String := #[]
  let mut specCount : Nat := 0
  for i in [:mods.size] do
    let m := mods[i]!
    unless inList m specModules do continue
    specCount := specCount + 1
    for imp in env.header.moduleData[i]!.imports do
      unless inList imp.module (specModules ++ trustedLibraries) do
        errs := errs.push s!"OnlyTrustedImports: {m} imports {imp.module}, not a spec module or a trusted library"
  unless errs.isEmpty do
    throwError m!"{String.intercalate "\n" errs.toList}"
  logInfo m!"LakeRules: OnlyTrustedImports: OK ({specCount} spec modules)"

#only_trusted_imports

end Trust
