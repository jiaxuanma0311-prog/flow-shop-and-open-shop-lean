import JointTerminalState
import JointOutlay
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 6000

variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p)
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (m : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)

theorem assembled (fit : Fits 501 100 d)
    (prime : i = Prime.row (F.input x v k).length) (big : 240*depth ≤ i+2)
    (size : Joint.Orders.threshold 26 ≤ i+2)
    (good : ValidTable format CheckWork.run i w) (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.FromSAT.Den p a z d))
    {visits : List ℕ} (paid : visits.sum ≤ Work.Build.total H D (F.input x v k).length a) :
    letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
    letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
    letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
    letI := tapeOrder g s
    letI : DecidableEq (finish g s).Readout := inferInstanceAs
      (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
    letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
    letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
    letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
    let q := (F.input x v k).length
    let o := showOrder g s m legal
    let table := o.build H (loaded H good big)
    (table.data.query table.describes.valid 1 d A = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true) ∧
    rowCost q + CheckWork.materialTime i w + visits.sum +
      (price H i w + (table.fee + o.graphs H)) ≤ budget H D a z q := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  intro q o table
  obtain ⟨result,_,cost⟩ := matrix (finish g s) (numberedPorts g s) legal o H
    prime fit big size good large threshold quality
  exact ⟨result,within H D a z prime good.1 paid cost⟩

end
end SharpFlow.Advice.Eliminate.Wiring
