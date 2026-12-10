import solution
import window.critical_thirty_one_sixteenths

/-!
# Axiom audit

Checks that the two main theorems (`EllipsoidFittingChallenge.threshold_positive` and
`threshold_negative`, proved in `solution.lean`), and every project declaration, use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Besides `solution`, it imports the earlier certificate
proof (`window/critical_thirty_one_sixteenths.lean`), which `solution` no longer uses, so that it is
audited too. In particular no `sorry` (`sorryAx`) and no `native_decide` (`Lean.ofReduceBool`) is
allowed.

Run with `lake env lean scripts/check_axioms.lean`. The command fails (non-zero exit status) on
the first violation.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut names := #[``EllipsoidFittingChallenge.threshold_positive,
    ``EllipsoidFittingChallenge.threshold_negative]
  for name in names do
    unless env.contains name do
      throwError "main theorem {name} not found"
  for (name, _) in env.constants.toList do
    if (`EllipsoidFitting).isPrefixOf ((privateToUserName? name).getD name) then
      names := names.push name
  for name in names do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on disallowed axiom {axiomName}"
  logInfo m!"The main theorems and {names.size - 2} project declarations: only propext, \
    Classical.choice, Quot.sound."
