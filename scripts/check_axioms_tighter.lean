import tighter.main

/-!
# Axiom audit of the tighter window

Checks that the tighter-window theorem `relativeWindow_one_eighth` of `tighter/main.lean`, and every
project declaration it imports, use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
In particular no `sorry` (`sorryAx`) and no `native_decide` (`Lean.ofReduceBool`) is allowed.

Run with `lake env lean scripts/check_axioms_tighter.lean` after `lake build tighter.main`. The
command fails (non-zero exit status) on the first violation.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let main := [``EllipsoidFitting.TighterWindow.relativeWindow_one_eighth]
  let mut names := main.toArray
  for name in names do
    unless env.contains name do
      throwError "theorem {name} not found"
  for (name, _) in env.constants.toList do
    if (`EllipsoidFitting).isPrefixOf ((privateToUserName? name).getD name) then
      names := names.push name
  for name in names do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on disallowed axiom {axiomName}"
  logInfo m!"The tighter-window theorem and {names.size - 1} project declarations: only \
    propext, Classical.choice, Quot.sound."
