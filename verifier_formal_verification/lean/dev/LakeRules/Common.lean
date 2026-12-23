module
public import Lean

public section

/-! # What two or more rules of `LakeRules/` share

Helpers only: this file checks nothing. -/

namespace Trust
open Lean Meta

/-- The spec's modules and the libraries they may import (module name prefixes). `comparator/Challenge.lean` takes
the spec's modules from the files of `spec/` and has its own lists (`generatedData`, `externalLibraries`, without
`Sail`, which only the Sail model imports). The audit goes by that file, and nothing checks that these agree with
it. -/
def specModules : List Name := [`Machine, `Protocol, `Fields]
def trustedLibraries : List Name := [`Init, `Mathlib, `SailRV32, `Sail, `Image, `ImageMop]

/-- Every module of ours that the rules see (module name prefixes): the spec, the proofs, the images, the audit's
solution and the rules. Not the tests (`test/`), which no rule imports: `test/Test.lean` has its own check. -/
def ourModules : List Name :=
  [`Machine, `Protocol, `Fields, `Proof, `Image, `ImageMop, `Solution, `LakeRules]

def inList (m : Name) (l : List Name) : Bool := l.any (·.isPrefixOf m)

/-- The module that declares `n`: an imported module, or the file being built. -/
def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- Every constant: the imported ones, then those of the file being built. -/
def allConstants (env : Environment) : List (Name × ConstantInfo) :=
  (env.constants.map₁.fold (fun acc n c => acc.push (n, c)) #[]).toList ++ env.constants.map₂.toList

/-- Generated with a type, a constructor or by the elaborator (not written as a declaration). -/
def autoDecl (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  u.hasMacroScopes || u.isInternal || isReservedName env n || env.isConstructor n || isAuxRecursor env n
    || isNoConfusion env n || isRecCore env n || isMatcherCore env n || env.isProjectionFn n ||
  match n with
  | .str p s => s.startsWith "proof_" || s.startsWith "match_" || s == "eq_def"
      || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
      || (env.isConstructor p && ["injEq", "inj", "sizeOf_spec", "elim"].contains s)
      || ((env.find? p).any (· matches .inductInfo _) && ["ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx",
          "noConfusionType", "ndrec", "ndrecOn", "ofNat"].contains s)
  | _ => false

end Trust
