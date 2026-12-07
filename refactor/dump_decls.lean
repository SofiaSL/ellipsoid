import solution

/-!
# Declaration dump for the refactor catalog

Writes one JSON object per declaration made in a project module (including private ones) to `refactor/decls.jsonl`: name, module, kind, source range, conclusion head constant,
number of binders, and the project/library constants used by the statement and by the body.
Run with `lake env lean refactor/dump_decls.lean`.
-/

open Lean Meta Elab Command

private def projectRoots : List Name :=
  [`graph, `linalg, `model, `proof, `quantitative, `random_matrix, `window, `challenge, `solution]

private def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    projectRoots.any (·.isPrefixOf m) && !((privateToUserName? n).getD n).isInternalDetail
      && !isAuxRecursor env n && !isNoConfusion env n

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

private def headOf (t : Expr) : Nat × String :=
  let rec go (e : Expr) (k : Nat) : Nat × Expr :=
    match e with
    | .forallE _ _ b _ => go b (k+1)
    | .mdata _ b => go b k
    | _ => (k, e)
  let (k, b) := go t 0
  let h := match b.getAppFn with
    | .const c _ => toString c
    | .sort _ => "Sort"
    | .bvar _ => "<bvar>"
    | _ => "<other>"
  (k, h)

private def consts (e : Expr) : Array Name :=
  e.getUsedConstants.filter fun c => !c.isInternalDetail

run_cmd do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "refactor/decls.jsonl" .write
  let mut count := 0
  for (name, ci) in env.constants.toList do
    unless isProject env name do continue
    if ci matches .ctorInfo _ | .recInfo _ then continue
    let some rng ← liftCoreM (findDeclarationRanges? name) | continue
    let some mod := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[mod.toNat]!
    let (nb, hd) := headOf ci.type
    let body := match ci with
      | .thmInfo v => consts v.value
      | .defnInfo v => consts v.value
      | _ => #[]
    let j := Json.mkObj [
      ("name", toString ((privateToUserName? name).getD name)),
      ("private", toJson (privateToUserName? name).isSome), ("module", toString modName), ("kind", kindOf ci),
      ("start", rng.range.pos.line), ("stop", rng.range.endPos.line),
      ("binders", nb), ("head", hd),
      ("type_consts", toJson ((consts ci.type).map toString)),
      ("body_consts", toJson (body.map toString))]
    h.putStrLn j.compress
    count := count + 1
  logInfo m!"dumped {count} declarations"
