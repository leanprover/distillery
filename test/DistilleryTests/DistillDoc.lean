import Distillery.Tactic.Distill.Frontend

/-!
# The documentation of `distill`

The syntax of `distill` is no alternative form of core's `vcgen`, so the hover of `distill` shows
no docstring of `vcgen`. The module doc of `Distillery.Tactic.Distill.Frontend` describes
`distill`. The test pins the deviation "the frontend of `distill`" (`D11`) of `dev/vcgen-fork.md`.
-/

/-- info: none -/
#guard_msgs in
#eval show Lean.CoreM (Option String) from do
  Lean.findDocString? (← Lean.getEnv) ``Distillery.Tactic.Distill.distillTac
