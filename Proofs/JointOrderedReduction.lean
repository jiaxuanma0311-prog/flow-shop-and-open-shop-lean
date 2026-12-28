import JointOrderedCost
import JointInvoice
import JointConsequence

namespace SharpFlow.Advice.Eliminate.Wiring
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Literature Closing Closing.FromSAT
set_option maxHeartbeats 800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 7000

/-- The input table is in topological order. The cost of translating
it to NAND and writing the answer wire is charged at each call. -/
theorem from_table {gen : ℕ → Ordered.Table × ℕ}
    (written : ∀ n, (gen n).1.rows.length ≤ (gen n).2)
    (time : CheckWork.Small (fun n => (gen n).2)) {f : Bits → Bool}
    (correct : ∀ x : Bits, (gen x.length).1.eval x = f x)
    (step : Transfer f) :
    Invoice.Solves (Ordered.emit gen) :=
  Invoice.complete (Ordered.emit gen) (Ordered.write gen) (Ordered.fast written time)
    (Ordered.correct correct) step

variable {p : Parameters} {a z d c : ℕ} {A : Algorithm} {R : Quote.Solver}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

/-- This implication still needs an effective generator for the
particular action below. The correctness condition covers all strings,
including malformed requests and unsuccessful guesses of advice. -/
theorem ordered_reduction (matched : Quote.Matches R A) (fast : Quote.Timed R c)
    (fit : Fits 501 100 d) (feasible : Feasible A) (j : Scale) (N : ℕ)
    (gen : ℕ → Ordered.Table × ℕ)
    (written : ∀ n, (gen n).1.rows.length ≤ (gen n).2)
    (time : CheckWork.Small (fun n => (gen n).2))
    (sem : ∀ x : Bits, (gen x.length).1.eval x = action H Q ds ok hz d (2*N) R x) :
    Counterexample A j N (1/(Den p a z d:ℝ)) ∨ Invoice.Solves (Ordered.emit gen) := by
  rcases reduction H Q ds ok hz matched fast fit feasible j N with bad | h
  · exact Or.inl bad
  exact Or.inr (from_table written time sem h.2.2)

end SharpFlow.Advice.Eliminate.Wiring
