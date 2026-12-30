import UniformWorkPricing
import UniformWorkCells
import UniformWorkFront
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
noncomputable section
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z d L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

variable {f : Quote.Dense → Quote.Rational.Answer}

namespace Terminal
variable {i k : ℕ} {F : Formula} {x v : Bits} [Fact (i+2).Prime]
    (g : Compact F x v k (i+1) a (overhead a p.A) z)
    (s : Work.State g.M (2*g.w) a)
    [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
    [DecidableEq s.P.I] [DecidableEq s.P.J]
    (masks : ∀ y, Work.Build.Mask (s.P.net.net y))
    (legal : ∀ y, ∃ l, g.M.game.valid y l)



def fields (u : Wiring.Paths i) : W :=
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let table := (showOrder g s masks legal).build H u
  sourceCells table

theorem restore (u : Wiring.Paths i) (w : Bits) (suc : (fetchPaths H i w).1 = some u) :
    W.pair (.nat i) (CellScan.program (.pair (encPaths (rawListing H i w))
      (fields H g s masks legal u))) = packet H g s masks legal u := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let table := (showOrder g s masks legal).build H u
  have paths : table.paths = u := rfl
  simp only [fetchPaths,Safe.run] at suc
  have eq := cells_source table (a:=rawListing H i w) (limit:=2^PathWork.depth 26 (i+2))
  rw [paths] at eq
  specialize eq suc
  exact congrArg (W.pair (.nat i)) eq

omit [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y] [DecidableEq s.P.J] in
/-- Concrete legality test on the table of unrepeated gates. -/
theorem verified (prime : i = Prime.row (F.input x v k).length)
    (yes : (Legal.program 36 (legalInput (p:=p) g s masks)).ok = true) :
    ∀ y, ∃ l, g.M.game.valid y l := by
  rw [admit_eval g s masks prime] at yes
  exact (left_ok g s masks prime).1.mp yes

private theorem reprice {s : W} {x : Bool × ℕ} (eq : s = firstBit x)
    (bill : ℕ) : s = firstBit (x.1,bill + x.2) := eq

theorem order_value (prime : i = Prime.row (F.input x v k).length)
    (u : Wiring.Paths i) (w : Bits) (suc : (fetchPaths H i w).1 = some u)
    {charge : W → W} (correct : Prices charge f d) (data : W)
    (computed : ∀ yes, data = fields H g s masks (verified (p:=p) g s masks prime yes) u) :
    (if (Legal.program 36 (legalInput (p:=p) g s masks)).ok then
      charge (.pair (.nat i) (CellScan.program (.pair (encPaths (rawListing H i w)) data)))
    else W.bit false) =
    firstBit (orderCall H g s masks prime u d (Quote.Rational.solver f)) := by
  unfold orderCall
  dsimp only
  by_cases yes : (Legal.program 36 (legalInput (p:=p) g s masks)).ok = true
  · have ok := yes
    rw [admit_eval g s masks prime] at ok
    change (admitLeft g s masks).1 = true at ok
    rw [if_pos yes,dif_pos ok,computed yes,restore H g s masks _ u w suc]
    exact reprice (submit H g s masks (verified (p:=p) g s masks prime yes) correct u)
      (admitLeft g s masks).2
  · have no := yes
    rw [admit_eval g s masks prime] at no
    change ¬ (admitLeft g s masks).1 = true at no
    rw [if_neg yes,dif_neg no]
    rfl

end Terminal
end
end SharpFlow.Advice.Eliminate.UniformWork
