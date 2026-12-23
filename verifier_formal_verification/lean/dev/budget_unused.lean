import LakeRules.ClaimsToProofs
import LakeRules.NoAxiomsOrUnsafeCode

/-! # The declarations of `proof/` that nothing uses (for `module_budget.py`)

Lists the declarations of `proof/` that no claim's proof (the theorems of `comparator/Solution.lean`) and no
spec declaration reaches, and per module of `proof/` the number of declarations counted. Not counted: the tactic
modules (`tacticModules`), what Lean generates (`autoDecl`) and elaboration-time code (`metaType`). Writes them to
`.lake/budget-unused.tsv`: a line `count <module> <unused> <counted>` per module, a line `unused <module>
<declaration>` per unused declaration (tab-separated). `module_budget.py check` reads it and writes
`.lake/unused-proofs.txt`. A lemma of `proof/` that only the tests (`test/`) use counts as unused. A report: it never
fails the build, and no rule imports this file. -/

namespace Trust
open Lean Elab Command

elab "#budget_unused" : command => do
  let env ← getEnv
  let isSpec (n : Name) : Bool := inList (modOf env n) specModules
  let consts := allConstants env
  -- what the claims' proofs and the spec reach in our modules
  let roots := ((consts.filter fun (n, _) => isSpec n || modOf env n == `Solution).map (·.1)).toArray
  let mut seen : NameSet := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet do
      if !seen.contains c && inList (modOf env c) ourModules then todo := todo.push c
  let counted := consts.filter fun (n, ci) =>
    let m := modOf env n
    m.getRoot == `Proof && !inList m tacticModules && !autoDecl env n && !metaType ci
  let mut perModule : Std.HashMap Name (Nat × Nat) := {}
  let mut unused : Array String := #[]
  for (n, _) in counted do
    let m := modOf env n
    let (u, t) := perModule.getD m (0, 0)
    let isUnused := !seen.contains n
    perModule := perModule.insert m (if isUnused then u + 1 else u, t + 1)
    if isUnused then unused := unused.push s!"unused\t{m}\t{n}"
  let counts := perModule.toArray.map (fun (m, u, t) => s!"count\t{m}\t{u}\t{t}")
  let lines := counts.qsort (· < ·) ++ unused.qsort (· < ·)
  let lean := (((← getFileName) : System.FilePath).parent.bind (·.parent)).getD "."  -- dev/ is in lean/
  let out := lean / ".lake" / "budget-unused.tsv"
  try IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  catch e => logInfo m!"budget_unused: could not write {out}: {e.toMessageData}"
  logInfo m!"budget_unused: {unused.size} of {counted.length} declarations of proof/ reached by no claim's proof or \
    spec declaration ({out})"

#budget_unused

end Trust
