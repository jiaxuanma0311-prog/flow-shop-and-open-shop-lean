import T2.SchedEntries
import T2.SchedCurrent
import T2.SchedPassReal
import T2.SchedCosts

namespace FinalT2
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring UniformWork
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 8600
set_option exponentiation.threshold 6000

variable {p : Parameters} {i k a z d : ℕ} {F : Formula} {x v : Bits}
    {H : SharpFlow.Tests.Ports.Numbered.Provider} {U : Work.Provider p}
    [Fact (i+2).Prime]
    (r : Work.Build.Result H U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

include prime in
/-- Matrix and walk-table accounting, instantiated at the actual game and
the actual enumeration order, independently of any proposed optimizer. -/
theorem resources
    (passed : (Legal.program 36 (EndGame.wires r)).ok = true) (u : Wiring.Paths i) :
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  let g := r.compact
  let s := r.source.state
  let legal := Terminal.verified (p:=p) r.compact r.source.state r.source.masks prime passed
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let o := showOrder g s r.source.masks legal
  let table := o.build H u
  let q := (F.input x v k).length
  let b := Compact.exponent (overhead a p.A) z (seedFactor depth alphabet)
  let P := i+2
  let n := table.count
  let c := table.choices
  let m := c.count
  let A := table.route.matrix
  EndGame.entries r prime u passed = sourceCells table ∧
    (∀ m' j, m' < m → j < n → table.matrix[m']?.bind (fun row => row[j]?) = some (A m' j)) ∧
    4^P ≤ n ∧ n ≤ m ∧ m ≤ n*P^2*4^P ∧ m ≤ 2^((b+4)*P) ∧
    height A m n = P+1 ∧ (4^P ≤ variation A m n ∧ variation A m n ≤ m) ∧
    (∀ j, j < m → (∃! k, k < n ∧ 1 < A j k) ∧ ∀ k, 1 ≤ A j k ∧ A j k ≤ (m^2+1)*m+1) ∧
    table.fee ≤ 2^((30+15*(b+4))*P) ∧
    table.fee + o.graphs H ≤ (q+2)^(4*(30+15*(b+4))) + (q+2)^(1+power H (4*b+13)) := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  intro g s legal o table q b P n c m A
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  have eq : i+1+1 = Prime.row q+2 := by unfold q; omega
  exact ⟨rfl,uniform_resources (finish g s) (numberedPorts g s) legal o H u (cardinal i) eq⟩

#print axioms resources
#print axioms entries_gap
#print axioms failed_unsat
#print axioms SharpFlow.Choices.lemma5_real
#print axioms Counter.current_bound
#print axioms Counter.failure_rate
#print axioms Counter.late_blocks
#print axioms direct_sound
end
end FinalT2
