import UniformWorkTraversal
import UniformWorkLegal
import UniformWorkCells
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


/-- In the success branch, keep the path table alongside the request,
then check the gates. The final field reader gets the same request
from which the gates were built. -/
def finishRun (net cells charge : W → W) (s : W) : W :=
  let pre := s.fst
  let paths := s.snd
  let i := pre.snd.fst
  if (safeCheck (.pair i (.pair pre.fst.fst paths))).ok then
    if (Legal.program 36 (net pre)).ok then
      charge (.pair i (CellScan.program (.pair paths (cells pre))))
    else .bit false
  else .bit false

theorem finish_poly (h : CheckOps m) {net cells charge : W → W}
    (hn : m.poly net) (hc : m.poly cells) (hp : m.poly charge) :
    m.poly (finishRun net cells charge) := by
  have l := m.left m.identity
  have r := m.right m.identity
  have i := m.left (m.right l)
  have pathOk := m.compose (m.pair i (m.pair (m.left (m.left l)) r)) (safeCheck_poly h)
  have legal := m.compose (m.compose l hn) (admit_program h)
  have table := m.compose (m.pair r (m.compose l hc)) (cells_program h)
  have accept := m.compose (m.pair i table) hp
  have reject := m.const (.bit false)
  exact m.branch pathOk (m.branch legal accept reject) reject

/-- A successful table test only permits a local legality test.
No global goodness assertion is inferred for this candidate. -/
theorem finish_value (net cells charge : W → W) (b : Request p a z L)
    (fn : Wiring.Paths b.i → Bool × ℕ)
    (yes : ∀ u, (fetchPaths H b.i b.t.w).1 = some u →
      (if (Legal.program 36 (net (b.prepared H Q ds ok hz))).ok then
        charge (.pair (.nat b.i)
          (CellScan.program (.pair (b.table H) (cells (b.prepared H Q ds ok hz)))))
      else W.bit false) = firstBit (fn u)) :
    finishRun net cells charge (.pair (b.prepared H Q ds ok hz) (b.table H)) =
      firstBit (orReject fn (fetchPaths H b.i b.t.w).1) := by
  let s := b.prepared H Q ds ok hz
  change (if (safeCheck (b.testInput H)).ok then
      (if (Legal.program 36 (net s)).ok then
        charge (.pair (.nat b.i) (CellScan.program (.pair (b.table H) (cells s))))
      else W.bit false) else W.bit false) = _
  rw [Request.test_spec]
  cases outcome : (fetchPaths H b.i b.t.w).1 with
  | none => rfl
  | some u => exact yes u outcome

end
end SharpFlow.Advice.Eliminate.UniformWork
