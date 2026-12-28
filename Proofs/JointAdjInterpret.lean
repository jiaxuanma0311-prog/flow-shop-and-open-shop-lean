import JointAdjFamily
import JointAdjReadCorrect
import JointOrderedReduction

namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
open CheckWork Sampling.Flexible.Tagged
set_option maxHeartbeats 600000
set_option maxRecDepth 3700

/-- Consequences used from a single-output family in the adjacency
representation. These describe the unconverted Boolean circuit.
The uniformity and running time assumptions are kept separate. -/
structure Describes (C : ℕ → Access) (f : Bits → Bool) : Prop where
  size : Small (fun n => (C n).size.1)
  legal : ∀ n, (C n).Legal
  dag : ∀ n, Acyclic (C n)
  reads : ∀ n (x : Bits), x.length = n+1 → (C n).Solution x (f x)

theorem interpreted {C : ℕ → Access} {f : Bits → Bool}
    (spec : Describes C f) (empty : f [] = false) (x : Bits) :
    (tableFor C x.length).1.eval x = f x := by
  cases x with
  | nil => exact empty.symm
  | cons b xs =>
    have h := with_rank (spec.legal xs.length) (spec.dag xs.length)
    have sat := (C xs.length).solution h (spec.reads xs.length (b::xs) rfl)
    exact (C xs.length).read.1.table_eval (b::xs) ((C xs.length).valid h) sat

/-- Binding the same adjacency reader to both searches. No topological
order, height information or NAND representation is required as input. -/
theorem from_graph {C : ℕ → Access} {t : ℕ → ℕ} {f : Bits → Bool}
    (spec : Describes C f) (empty : f [] = false)
    (time : Small t) (cost : ∀ n, (C n).Timed (t n)) (step : Transfer f) :
    Invoice.Solves (emit (tableFor C)) :=
  from_table (writtenFor C) (boundFor spec.size time cost) (interpreted spec empty) step

end SharpFlow.Advice.Eliminate.Wiring.Ordered
