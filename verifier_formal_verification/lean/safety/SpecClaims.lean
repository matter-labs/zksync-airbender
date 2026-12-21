module
public import Lean

public section

/-! # The claims of the spec

What a claim is, for the rules (`SpecProofSplit.lean`, R-complete) and for the generator of `lake comparator`'s
challenge (`gen/comparator.sh`). It imports only Lean, so the challenge's list of claims is computed in an environment
that holds the spec and no proof. -/

namespace Trust
open Lean Meta

/-- The libraries `spec/` imports and its statements are stated in (module name prefixes), besides `spec/`
itself. -/
def trustedLibraries : List Name :=
  [`Init, `Mathlib, `SailRV32, `Sail, `Image, `ImageMop, `ExpectedOutputs]

/-- The spec's own modules (module name prefixes). -/
def specModules : List Name := [`Machine, `Protocol, `Fields]

/-- Definitions of type `Prop` without parameters in the spec that are not claims (none so far). -/
def notClaims : List Name := []

/-- Claims that are a spec predicate applied to closed arguments: the predicate, then each argument (a constant). -/
def appliedClaims : List (Name × List Name) := [(`Airbender.MachineChecks, [`RV.RomGeometry.regular])]

def inList (m : Name) (l : List Name) : Bool := l.any (·.isPrefixOf m)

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

/-- The claims of the spec, sorted by name: each its name `Claim.<constant>` (an applied claim: then the last
component of each argument) and its statement. A *claim* is a constant of a spec module that is a definition or an
inductive type (a `class` too) of type `Prop`, without parameters, unless listed in `notClaims`; or one of
`appliedClaims`. -/
def claims (env : Environment) : Array (Name × Expr) :=
  let mods := env.header.moduleNames
  let isSpec (n : Name) := (env.getModuleIdxFor? n).any fun i => inList mods[i.toNat]! specModules
  let plain := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    let kindOk := match ci with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true | _ => false
    if isSpec n && kindOk && ci.type.isProp && !autoDecl env n && !notClaims.contains n then
      acc.push (`Claim ++ n, Expr.const n (ci.levelParams.map .param))
    else acc
  let applied := appliedClaims.toArray.map fun (h, args) =>
    (args.foldl (fun c a => .str c a.getString!) (`Claim ++ h), mkAppN (.const h []) (args.toArray.map (.const · [])))
  (plain ++ applied).qsort (·.1.lt ·.1)

/-- A claim's statement as Lean source, with full names (a constant, or `@` a constant applied to constants). -/
def statementText (e : Expr) : String :=
  let name : Expr → String | .const n _ => n.toString | _ => "?"
  if e.getAppNumArgs == 0 then name e else " ".intercalate (("@" ++ name e.getAppFn) :: e.getAppArgs.toList.map name)

end Trust
