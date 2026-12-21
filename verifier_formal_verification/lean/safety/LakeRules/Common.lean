module
public import Lean
public import SpecClaims

public section

/-! # What two or more rules of `LakeRules/` share

Helpers only: this file checks nothing. -/

namespace Trust
open Lean

/-- Every module of ours (module name prefixes): the spec, the proofs, the images, the expected outputs and the
`Safety` library. -/
def ourModules : List Name :=
  [`Machine, `Protocol, `Fields, `Proof, `Image, `ImageMop, `ExpectedOutputs, `SpecClaims, `LakeRules]

/-- The module that declares `n`: an imported module, or the file being built. -/
def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- Every constant: the imported ones, then those of the file being built. -/
def allConstants (env : Environment) : List (Name × ConstantInfo) :=
  (env.constants.map₁.fold (fun acc n c => acc.push (n, c)) #[]).toList ++ env.constants.map₂.toList

end Trust
