import solution
import window.critical_thirty_one_sixteenths
import tighter.main
import tighter.ks_row_input_final
import tighter.ks_row_input_stretch
import tighter.small_ball_hybrid
import tighter.small_ball_assembly
import tighter.exact_covering_final
import tighter.exact_tower_conditional
import tighter.efron_stein
import tighter.gaussian_concentration_lipschitz
import tighter.gaussian_unconditional
import tighter.gordon_minmax_matE
import tighter.exact_ks44fix_conditional
import tighter.alptj_w2_colbound
import tighter.ks_prop_2_14_box
import tighter.model_bridge
open Lean Elab Command

/-! Writes `blueprint/decl_locations.json`: for every declaration named in `blueprint/lean_decls`
(written by `leanblueprint`/plasTeX), its source file and line range. `link_sources.py` uses it to
point the blueprint's declaration links at the GitHub sources. Run from the repository root:
`lake env lean blueprint/decl_locations.lean`. The `tighter` imports cover the declarations of the
chapter on the tighter window; they need `lake build TighterWindow`. -/

elab "#write_decl_locations" : command => do
  let env ← getEnv
  let names := ((← IO.FS.readFile "blueprint/lean_decls").splitOn "\n").map (·.replace " " "")
    |>.filter (!·.isEmpty)
  let mut entries : Array String := #[]
  for s in names do
    let n := s.toName
    let some idx := env.getModuleIdxFor? n | throwError "no module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    let some r ← liftCoreM (findDeclarationRanges? n) | throwError "no range for {n}"
    let path := (mod.toString.replace "." "/") ++ ".lean"
    entries := entries.push s!"  \"{s}\": [\"{path}\", {r.range.pos.line}, {r.range.endPos.line}]"
  IO.FS.writeFile "blueprint/decl_locations.json" ("{\n" ++ ",\n".intercalate entries.toList ++ "\n}\n")

#write_decl_locations
