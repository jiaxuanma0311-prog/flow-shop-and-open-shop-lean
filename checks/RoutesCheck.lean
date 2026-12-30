import T2.Main
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let grid := ``FinalT2.RoundGrid.feasible
  let old := ``SharpFlow.Routes.Layout.complete
  let mass := ``FinalT2.Path.finite_read_mass
  let tests := ``FlowShop.Game.simultaneous
  for root in #[``FinalT2.paperStatement, ``FinalT2.Results.alternative, ``FinalT2.Lifting.single,
                ``FinalT2.Flexible.matrix_core, ``FinalT2.Uniform.route_reply, ``FinalT2.entries_gap] do
    let (_, s) := ((Lean.CollectAxioms.collect root).run env).run {}
    for x in #[grid, ``FinalT2.RoundGrid.timed, ``FinalT2.RoundGrid.stamp, tests] do
      unless s.visited.contains x do throwError "Missing {x} at {root}"
    for x in #[old, ``SharpFlow.Advice.Eliminate.Reply.correct] do
      if s.visited.contains x then throwError "Still uses {x} at {root}"
    logInfo m!"{root}: grid and simultaneous tests checked. Old completion and reply excluded. Uses finite_read_mass: {s.visited.contains mass}"
  for root in #[``FinalT2.Path.Slots.export_bound, ``FinalT2.Path.Reference.conditional_mass] do
    let (_, s) := ((Lean.CollectAxioms.collect root).run env).run {}
    unless s.visited.contains mass do throwError "Missing {mass} at {root}"
    logInfo m!"{root}: finite_read_mass checked."
#print axioms FinalT2.paperStatement
#print axioms FinalT2.RoundGrid.feasible
#print axioms FlowShop.Game.simultaneous
#print axioms FinalT2.Path.finite_read_mass
#print axioms FinalT2.Path.Slots.export_bound
