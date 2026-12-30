import Lean
import PaperLink.OrthogonalSpan
import PaperLink.OrthogonalPairs
import PaperLink.OrthogonalCoset
import PaperLink.EqSix
import PaperLink.OrthogonalLink
set_option maxRecDepth 6000
set_option maxHeartbeats 0
open Lean Elab Command
#check FlowShop.Game.Slice.finrank_total
#print axioms FlowShop.Game.Slice.finrank_total
#check FlowShop.Game.Slice.finrank_domain
#print axioms FlowShop.Game.Slice.finrank_domain
#check FlowShop.Game.Slice.assemble_bijective
#print axioms FlowShop.Game.Slice.assemble_bijective
#check FlowShop.Game.Slice.assemble_apply
#print axioms FlowShop.Game.Slice.assemble_apply
#check FlowShop.Game.Slice.assemble_avg
#print axioms FlowShop.Game.Slice.assemble_avg
#check FlowShop.Game.Slice.assemble_inner
#print axioms FlowShop.Game.Slice.assemble_inner
#check FlowShop.Game.Slice.z_lin_product
#print axioms FlowShop.Game.Slice.z_lin_product
#check FlowShop.Game.Slice.lin_lin_product
#print axioms FlowShop.Game.Slice.lin_lin_product
#check FlowShop.Game.Slice.z_lin_orthogonal
#print axioms FlowShop.Game.Slice.z_lin_orthogonal
#check FlowShop.Game.Slice.lin_lin_orthogonal
#print axioms FlowShop.Game.Slice.lin_lin_orthogonal
#check FlowShop.Game.Slice.smooth_reconstruct
#print axioms FlowShop.Game.Slice.smooth_reconstruct
#check FlowShop.Game.Slice.reconstruct
#print axioms FlowShop.Game.Slice.reconstruct
#check FlowShop.Game.Slice.parseval
#print axioms FlowShop.Game.Slice.parseval
#check FlowShop.Game.Slice.eq6
#print axioms FlowShop.Game.Slice.eq6
#check PaperLink.Orthogonal.split
#print axioms PaperLink.Orthogonal.split
#check PaperLink.Orthogonal.maximizer
#print axioms PaperLink.Orthogonal.maximizer
#check PaperLink.Orthogonal.equation6
#print axioms PaperLink.Orthogonal.equation6
#check FinalT2.Fourier.mu_le
#print axioms FinalT2.Fourier.mu_le
#check FinalT2.Fourier.energy_eq
#print axioms FinalT2.Fourier.energy_eq
#check FinalT2.Fourier.joint
#print axioms FinalT2.Fourier.joint
#check PaperLink.Orthogonal.identify
#print axioms PaperLink.Orthogonal.identify
run_cmd do
  let env ← getEnv
  let mut state : Lean.CollectAxioms.State := {}
  let targets : Array Name := #[`FlowShop.Game.Slice.finrank_total, `FlowShop.Game.Slice.finrank_domain, `FlowShop.Game.Slice.assemble_bijective, `FlowShop.Game.Slice.assemble_apply, `FlowShop.Game.Slice.assemble_avg, `FlowShop.Game.Slice.assemble_inner, `FlowShop.Game.Slice.z_lin_product, `FlowShop.Game.Slice.lin_lin_product, `FlowShop.Game.Slice.z_lin_orthogonal, `FlowShop.Game.Slice.lin_lin_orthogonal, `FlowShop.Game.Slice.smooth_reconstruct, `FlowShop.Game.Slice.reconstruct, `FlowShop.Game.Slice.parseval, `FlowShop.Game.Slice.eq6, `PaperLink.Orthogonal.split, `PaperLink.Orthogonal.maximizer, `PaperLink.Orthogonal.equation6, `FinalT2.Fourier.mu_le, `FinalT2.Fourier.energy_eq, `FinalT2.Fourier.joint, `PaperLink.Orthogonal.identify]
  for target in targets do
    let some ci := env.find? target | throwError "Unknown {target}"
    unless ci.isTheorem do throwError "Not a theorem: {target}"
    let (_, s) := ((Lean.CollectAxioms.collect ci.name).run env).run state
    state := s
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"PASS {targets.size} selected theorems on incremental build. Axioms: {state.axioms}"
