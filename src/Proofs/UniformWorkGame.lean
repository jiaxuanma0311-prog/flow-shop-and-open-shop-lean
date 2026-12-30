import UniformWorkFields
import UniformWorkPipeline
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

namespace EndGame

variable {i k : ℕ} {F : Formula} {x v : Bits}
    {G : SharpFlow.Tests.Ports.Numbered.Provider}
    [Fact (i+2).Prime]
    (r : Work.Build.Result G U F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)

def wires : W :=
  letI := r.source.eqI
  legalInput (p:=p) r.compact r.source.state r.source.masks

def entries (u : Wiring.Paths i) (passed : (Legal.program 36 (wires r)).ok = true) : W :=
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  let legal := Terminal.verified (p:=p) r.compact r.source.state r.source.masks prime passed
  Terminal.fields G r.compact r.source.state r.source.masks legal u

private theorem forget_cost (out : Bool × ℕ) (bill : ℕ) :
    firstBit (out.1,bill) = firstBit out := rfl

theorem cost_free (w : Bits) (d : ℕ) (R : Quote.Solver) :
    firstBit (withSolver r prime w d R) =
      firstBit (orReject (quoted r prime d R) (fetchPaths G i w).1) := by
  unfold withSolver
  dsimp only
  exact forget_cost (orReject (quoted r prime d R) (fetchPaths G i w).1) _

theorem outcome (w : Bits) (u : Wiring.Paths i)
    (suc : (fetchPaths G i w).1 = some u)
    {charge : W → W} (correct : Prices charge f d) (data : W)
    (computed : ∀ yes, data = entries r prime u yes) :
    (if (Legal.program 36 (wires r)).ok then
      charge (.pair (.nat i) (CellScan.program (.pair (encPaths (rawListing G i w)) data)))
    else W.bit false) =
    firstBit (quoted r prime d (Quote.Rational.solver f) u) := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact Terminal.order_value G r.compact r.source.state r.source.masks prime u w suc
    correct data computed

end EndGame

/-- The two unfinished output tables of the game construction.
Both are proof obligations for this reduction. -/
def GateData (L : ℕ) (net : W → W) :=
  ∀ b : Request p a z L,
    letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
    net (b.prepared H Q ds ok hz) = EndGame.wires (b.game H Q ds ok hz)

def CellData (L : ℕ) (cells : W → W) :=
  ∀ b : Request p a z L, ∀ u, (fetchPaths H b.i b.t.w).1 = some u →
    letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
    ∀ yes, cells (b.prepared H Q ds ok hz) =
      EndGame.entries (b.game H Q ds ok hz) b.valid.eq u yes


theorem reaches {charge net cells : W → W} (hp : Prices charge f d)
    (gatesBuilt : GateData H Q ds ok hz L net)
    (cellsBuilt : CellData H Q ds ok hz L cells) (b : Request p a z L) :
    finishRun net cells charge (.pair (b.prepared H Q ds ok hz) (b.table H)) =
      firstBit (b.result H Q ds ok hz d (Quote.Rational.solver f)) := by
  letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
  let r := b.game H Q ds ok hz
  let R := Quote.Rational.solver f
  have endStep := EndGame.cost_free r b.valid.eq b.t.w d R
  refine Eq.trans ?_ endStep.symm
  refine finish_value H Q ds ok hz net cells charge b (quoted r b.valid.eq d R) ?_
  intro u suc
  rw [gatesBuilt b]
  exact EndGame.outcome r b.valid.eq b.t.w u suc hp _ (cellsBuilt b u suc)

end
end SharpFlow.Advice.Eliminate.UniformWork
