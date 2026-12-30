import JointStageCost
import JointStageResult
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open SharpFlow.Tests.Ports.Numbered Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {D : Work.Provider p}
    (r : Work.Build.Result H D F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)


theorem answer_bound (f : Paths i) (d : ℕ) (A : Algorithm) :
    (answer r prime f d A).2 ≤ stageBudget H (overhead a p.A) z (F.input x v k).length := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact stage_bound H r.compact r.source.state r.source.masks prime f d A

theorem filter_cost {X : Type} {bound : ℕ} (s : Option X) (f : X → Bool × ℕ)
    (paid : ∀ x, (f x).2 ≤ bound) : (orReject f s).2 ≤ bound := by
  cases s with
  | none => exact Nat.zero_le _
  | some x => exact paid x

theorem execute_bound (w : Bits) (d : ℕ) (A : Algorithm) :
    (execute r prime w d A).2 ≤ stageBudget H (overhead a p.A) z (F.input x v k).length :=
  filter_cost (fetchPaths H i w).1 (fun f => answer r prime f d A)
    (fun f => answer_bound r prime f d A)

def reserve (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : Work.Provider p) (a z q : ℕ) :=
  budget H D a z q + ((q+2)^Safe.degree (seedFactor depth alphabet) +
    (q+2)^LocalLegal.computeDegree (overhead a p.A))

theorem reserve_small (G : SharpFlow.Tests.Ports.Numbered.Provider)
    (R : Work.Provider p) (u b : ℕ) : CheckWork.Small (reserve G R u b) :=
  (budget_small G R u b).add ((CheckWork.Small.par.pow _).add (CheckWork.Small.par.pow _))

def total (w : Bits) (d : ℕ) (A : Algorithm) :=
  rowCost (F.input x v k).length + CheckWork.materialTime i w + r.bills.sum +
    (price H i w + (fetchPaths H i w).2 + (execute r prime w d A).2)

theorem paid (length : w.length = CheckWork.numX i) (d : ℕ) (A : Algorithm) :
    total r prime w d A ≤ reserve H D a z (F.input x v k).length := by
  have left := execute_bound r prime w d A
  have paths := fetch_cost H prime w
  have emitted := price_le H w prime
  have decode := CheckWork.material_bound i w length
  have test := (Prime.Search.query (F.input x v k).length).2.1.trans prime.symm
  have descent := r.cost
  unfold total reserve budget workLimit
  rw [test]
  unfold stageBudget matrixBudget at left
  dsimp only at left ⊢
  omega

end
end SharpFlow.Advice.Eliminate.Wiring
