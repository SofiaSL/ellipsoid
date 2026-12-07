import solution
/-! List project declarations that nothing reaches from the two main theorems, `model/basic.lean`,
or a declaration named in `blueprint/lean_decls`. Reachability follows the constants used by
types and values, through auxiliary declarations (`proof_1`, `match_1`, equation lemmas) too.
Output lines: `name<TAB>module<TAB>kind`. Run with
`lake env lean refactor/dead_code.lean > refactor/dead_code.txt`. -/
open Lean Meta Elab Command

private def roots : List Name :=
  [`graph, `linalg, `model, `proof, `quantitative, `random_matrix, `window, `challenge, `solution]

run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let isProj (n : Name) : Bool := match modOf n with
    | some m => roots.any (·.isPrefixOf m)
    | none => false
  let blueprint ← IO.FS.lines "blueprint/lean_decls"
  let mut todo : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some m := modOf n then
      if m == `solution || m == `model.basic then todo := todo.push n
  for s in blueprint do
    let n := (s.dropWhile (· == ' ')).toString.toName
    if env.contains n then todo := todo.push n
  let mut seen : Std.HashSet Name := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    -- structures/inductives: their constructors, recursors and projections
    if let .inductInfo ii := ci then used := used ++ ii.ctors.toArray
    if let .ctorInfo ci' := ci then used := used.push ci'.induct
    for c in used do
      if isProj c && !seen.contains c then todo := todo.push c
  -- anything that mentions a reached declaration's name as a prefix (equation lemmas,
  -- `match_` and `proof_` helpers) belongs to it; reaching the parent is enough
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    unless isProj n do continue
    if seen.contains n then continue
    let u := (privateToUserName? n).getD n
    if u.isInternalDetail then continue
    if isAuxRecursor env n || isNoConfusion env n then continue
    if let .ctorInfo _ := ci then continue
    if (env.getProjectionFnInfo? n).isSome then continue
    -- skip declarations whose parent (e.g. a structure) is reached
    if !u.isAtomic && seen.contains u.getPrefix && (env.find? u.getPrefix).any (·.isInductive) then
      continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | _ => "other"
    out := out.push s!"{u}\t{(modOf n).get!}\t{kind}"
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
