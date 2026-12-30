import Lean
import T1.Complete

open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let files : Array Name := #[`T1.Addresses,
    `T1.Base,
    `T1.Batches,
    `T1.Columns,
    `T1.Complete,
    `T1.Cost,
    `T1.CostInput,
    `T1.CostLedger,
    `T1.CostPrefix,
    `T1.CostPrepare,
    `T1.CostSearch,
    `T1.CostTotal,
    `T1.CostWords,
    `T1.Doubling,
    `T1.Encoding,
    `T1.Execute,
    `T1.Fee,
    `T1.Final,
    `T1.Horizon,
    `T1.Initial,
    `T1.Layout,
    `T1.Li,
    `T1.LoadScan,
    `T1.Mass,
    `T1.Output,
    `T1.OutputCost,
    `T1.Positions,
    `T1.Prefix,
    `T1.Restore,
    `T1.Round,
    `T1.RoundBounds,
    `T1.Run,
    `T1.ScanInput,
    `T1.Scatter,
    `T1.Schedule,
    `T1.SinglePass,
    `T1.Sparse,
    `T1.Total,
    `T1.Windows]
  let mut state : Lean.CollectAxioms.State := {}
  let mut total := 0
  for file in files do
    let some idx := env.getModuleIdx? file | throwError "Missing import {file}"
    let mut cnt := 0
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if ci.isTheorem then
        cnt := cnt + 1


      if let .axiomInfo ax := ci then
        unless ax.isUnsafe do
          throwError "Project assumption {ci.name}"
      if ci.isTheorem then
        let (_, s) := ((Lean.CollectAxioms.collect ci.name).run env).run state
        state := s
    logInfo m!"{file}: {cnt} theorem declarations"
    total := total + cnt
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected assumption: {ax}"
  logInfo m!"Audited {files.size} modules, {total} theorem declarations including generated ones."
  logInfo m!"Transitive axioms: {state.axioms}"


#print FinalT1.Li
#print FinalT1.Shop.Certified
#check FinalT1.Visits.observation1
#print axioms FinalT1.Visits.observation1
#check FinalT1.Shop.lower
#print axioms FinalT1.Shop.lower
#check FinalT1.Shop.nominal
#print axioms FinalT1.Shop.nominal
#check FinalT1.Shop.classes_min_log
#print axioms FinalT1.Shop.classes_min_log
#check FinalT1.Shop.budget
#print axioms FinalT1.Shop.budget
#check FinalT1.Shop.space
#print axioms FinalT1.Shop.space
#check FinalT1.Shop.legal
#print axioms FinalT1.Shop.legal
#check FinalT1.norm
#print axioms FinalT1.norm
#check FinalT1.li_spec
#print axioms FinalT1.li_spec
#check FinalT1.row_to_batch
#print axioms FinalT1.row_to_batch
#check FinalT1.Shop.route
#print axioms FinalT1.Shop.route
#check FinalT1.Shop.batch
#print axioms FinalT1.Shop.batch
#check FinalT1.Shop.process_spec
#print axioms FinalT1.Shop.process_spec
#check FinalT1.Shop.schedule
#print axioms FinalT1.Shop.schedule
#check FinalT1.Shop.makespan_eq
#print axioms FinalT1.Shop.makespan_eq
#check FinalT1.Cost.inputExecution
#print axioms FinalT1.Cost.inputExecution
#check FinalT1.Cost.singlePass
#print axioms FinalT1.Cost.singlePass
#check FinalT1.Shop.scatter_ok
#print axioms FinalT1.Shop.scatter_ok
#check FinalT1.Shop.write_unique
#print axioms FinalT1.Shop.write_unique
#check FinalT1.Shop.materialCost_le
#print axioms FinalT1.Shop.materialCost_le
#check FinalT1.Cost.instantiation
#print axioms FinalT1.Cost.instantiation
#check FinalT1.Cost.resources
#print axioms FinalT1.Cost.resources
#check FinalT1.Cost.uniform_polynomial
#print axioms FinalT1.Cost.uniform_polynomial
#check FinalT1.Output.actual
#print axioms FinalT1.Output.actual
#check FinalT1.Shop.total
#print axioms FinalT1.Shop.total
#check FinalT1.theorem1
#print axioms FinalT1.theorem1
#check FinalT1.corollary1
#print axioms FinalT1.corollary1
#check FinalT1.zero
#print axioms FinalT1.zero
#check FinalT1.complete
#print axioms FinalT1.complete

