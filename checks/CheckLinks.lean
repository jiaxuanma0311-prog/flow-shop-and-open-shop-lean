import Lean
import PaperLink.Upper
import T1.Complete
import PaperLink.FlowUpper
import PaperLink.Joint
import PaperLink.RevisitOpt
import PaperLink.OpenGap
import T4.Final
import T4.Before
import PaperLink.OpenValue
set_option maxRecDepth 6000
set_option maxHeartbeats 0
open Lean Elab Command
#check PaperLink.Upper.theorem1
#print axioms PaperLink.Upper.theorem1
#check PaperLink.Upper.corollary1
#print axioms PaperLink.Upper.corollary1
#check FinalT1.theorem1
#print axioms FinalT1.theorem1
#check FinalT1.corollary1
#print axioms FinalT1.corollary1
#check FinalT1.zero
#print axioms FinalT1.zero
#check FinalT1.complete
#print axioms FinalT1.complete
#check PaperLink.Flow.upper_m
#print axioms PaperLink.Flow.upper_m
#check PaperLink.Flow.upper_parameters
#print axioms PaperLink.Flow.upper_parameters
#check PaperLink.Flow.height_eq
#print axioms PaperLink.Flow.height_eq
#check PaperLink.Flow.variation_eq
#print axioms PaperLink.Flow.variation_eq
#check PaperLink.Flow.exists_feasible_iff_rectangular
#print axioms PaperLink.Flow.exists_feasible_iff_rectangular
#check PaperLink.Flow.same_scale
#print axioms PaperLink.Flow.same_scale
#check PaperLink.Flow.same_optimum
#print axioms PaperLink.Flow.same_optimum
#check PaperLink.Flow.linear_scales
#print axioms PaperLink.Flow.linear_scales
#check PaperLink.Flow.bad_of_simultaneous
#print axioms PaperLink.Flow.bad_of_simultaneous
#check PaperLink.Flow.joint_of_reduction
#print axioms PaperLink.Flow.joint_of_reduction
#check PaperLink.JobShop.feasible_iff
#print axioms PaperLink.JobShop.feasible_iff
#check PaperLink.JobShop.attained_iff
#print axioms PaperLink.JobShop.attained_iff
#check PaperLink.JobShop.integral_optimum
#print axioms PaperLink.JobShop.integral_optimum
#check PaperLink.JobShop.approx_iff_real
#print axioms PaperLink.JobShop.approx_iff_real
#check FinalT4.theorem4
#print axioms FinalT4.theorem4
#check PaperLink.OpenShop.exact_gap
#print axioms PaperLink.OpenShop.exact_gap
#check PaperLink.OpenShop.read_answer
#print axioms PaperLink.OpenShop.read_answer
#check FinalT4.theorem4_full
#print axioms FinalT4.theorem4_full
#check FinalT4.timed_map
#print axioms FinalT4.timed_map
#check FinalT4.inapproximable
#print axioms FinalT4.inapproximable
#check FinalT4.before_readouts
#print axioms FinalT4.before_readouts
#check PaperLink.OpenShop.extract_approximates
#print axioms PaperLink.OpenShop.extract_approximates
#check PaperLink.OpenShop.timedValue_bits
#print axioms PaperLink.OpenShop.timedValue_bits
#check PaperLink.OpenShop.timedValue_fast
#print axioms PaperLink.OpenShop.timedValue_fast
#check PaperLink.OpenShop.schedule_to_sat
#print axioms PaperLink.OpenShop.schedule_to_sat
run_cmd do
  let env ← getEnv
  let mut state : Lean.CollectAxioms.State := {}
  let targets : Array Name := #[`PaperLink.Upper.theorem1, `PaperLink.Upper.corollary1, `FinalT1.theorem1, `FinalT1.corollary1, `FinalT1.zero, `FinalT1.complete, `PaperLink.Flow.upper_m, `PaperLink.Flow.upper_parameters, `PaperLink.Flow.height_eq, `PaperLink.Flow.variation_eq, `PaperLink.Flow.exists_feasible_iff_rectangular, `PaperLink.Flow.same_scale, `PaperLink.Flow.same_optimum, `PaperLink.Flow.linear_scales, `PaperLink.Flow.bad_of_simultaneous, `PaperLink.Flow.joint_of_reduction, `PaperLink.JobShop.feasible_iff, `PaperLink.JobShop.attained_iff, `PaperLink.JobShop.integral_optimum, `PaperLink.JobShop.approx_iff_real, `FinalT4.theorem4, `PaperLink.OpenShop.exact_gap, `PaperLink.OpenShop.read_answer, `FinalT4.theorem4_full, `FinalT4.timed_map, `FinalT4.inapproximable, `FinalT4.before_readouts, `PaperLink.OpenShop.extract_approximates, `PaperLink.OpenShop.timedValue_bits, `PaperLink.OpenShop.timedValue_fast, `PaperLink.OpenShop.schedule_to_sat]
  for target in targets do
    let some ci := env.find? target | throwError "Unknown {target}"
    unless ci.isTheorem do throwError "Not a theorem: {target}"
    let (_, s) := ((Lean.CollectAxioms.collect ci.name).run env).run state
    state := s
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"PASS {targets.size} selected theorems on incremental build. Axioms: {state.axioms}"
