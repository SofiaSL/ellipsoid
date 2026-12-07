import solution
/-! Report project theorems whose types are syntactically equal (`Expr` equality, so binder names
are ignored). Output: one line per group, tab-separated `name@module`. Run with
`lake env lean refactor/dup_types.lean > refactor/dup_types.txt`. -/
open Lean Meta Elab Command

private def roots : List Name :=
  [`graph, `linalg, `model, `proof, `quantitative, `random_matrix, `window, `challenge, `solution]

run_cmd do
  let env ← getEnv
  let mut buckets : Std.HashMap UInt64 (Array (Name × Expr)) := {}
  for (n, ci) in env.constants.toList do
    let .thmInfo ti := ci | continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless roots.any (·.isPrefixOf m) do continue
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    let t := ti.type
    buckets := buckets.insert t.hash ((buckets.getD t.hash #[]).push (n, t))
  let mut out := #[]
  for (_, arr) in buckets.toList do
    -- split each bucket into true equality classes
    let mut classes : Array (Array Name × Expr) := #[]
    for (n, t) in arr do
      match classes.findIdx? (·.2 == t) with
      | some j => classes := classes.modify j fun (ns, e) => (ns.push n, e)
      | none => classes := classes.push (#[n], t)
    for (ns, _) in classes do
      if ns.size > 1 then
        let ms := ns.map fun n =>
          s!"{(privateToUserName? n).getD n}@{env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!}"
        out := out.push ("\t".intercalate ms.toList)
  IO.println ("\n".intercalate out.toList)
