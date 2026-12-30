import JointFiniteSolver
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


variable {R : Quote.Solver} {c : ℕ}

def quoted (d : ℕ) (R : Quote.Solver) : Paths i → Bool × ℕ :=
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  fun f => orderCall H r.compact r.source.state r.source.masks prime f d R

theorem quoted_ok (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (d : ℕ) (f : Paths i) :
    let x₁ := quoted r prime d R f
    let x₂ := answer r prime f d (Quote.canonical A)
    x₁.1 = x₂.1 ∧
      x₁.2 ≤ x₂.2 + ((F.input x v k).length+2)^extra (overhead a p.A) z c := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact orderCall_ok H r.compact r.source.state r.source.masks prime matchTime time f d

theorem filter_bill {X : Type} {u : ℕ} (f g : X → Bool × ℕ) (o : Option X)
    (h : ∀ y, (f y).1 = (g y).1 ∧ (f y).2 ≤ (g y).2 + u) :
    (orReject f o).1 = (orReject g o).1 ∧ (orReject f o).2 ≤ (orReject g o).2 + u := by
  cases o with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some y => exact h y

def trial (w : Bits) (d : ℕ) (R : Quote.Solver) : Bool × ℕ :=
  orReject (quoted r prime d R) (fetchPaths H i w).1

theorem trial_ok (matchTime : Quote.Matches R A) (time : Quote.Timed R c) (d : ℕ) (w : Bits) :
    let data := fetchPaths H i w
  let out := orReject (quoted r prime d R) data.1
    let ideal := execute r prime w d (Quote.canonical A)
    out.1 = ideal.1 ∧
      out.2 ≤ ideal.2 + ((F.input x v k).length+2)^extra (overhead a p.A) z c :=
  filter_bill (quoted r prime d R) (fun f => answer r prime f d (Quote.canonical A))
    (fetchPaths H i w).1 (quoted_ok r prime matchTime time d)


def withSolver (w : Bits) (d : ℕ) (R : Quote.Solver) : Bool × ℕ :=
  let resultPaths := fetchPaths H i w
  let out := orReject (quoted r prime d R) resultPaths.1
  (out.1,rowCost (F.input x v k).length + CheckWork.materialTime i w + r.bills.sum +
    (price H i w + resultPaths.2 + out.2))

def allowance (G : SharpFlow.Tests.Ports.Numbered.Provider)
    (Q : Work.Provider p) (a z c q : ℕ) :=
  reserve G Q a z q + (q+2)^extra (overhead a p.A) z c

theorem allowance_small (G : SharpFlow.Tests.Ports.Numbered.Provider)
    (Q : Work.Provider p) (u b c : ℕ) : CheckWork.Small (allowance G Q u b c) :=
  (reserve_small G Q u b).add (CheckWork.Small.par.pow _)

theorem tally (x y u b : ℕ) (r s : Bool × ℕ)
    (same : r.1 = s.1 ∧ r.2 ≤ s.2 + b) (le : x + (y + s.2) ≤ u) :
    let t := (r.1,x + (y + r.2))
    t.1 = s.1 ∧ t.2 ≤ u+b := by
  exact ⟨same.1,by dsimp only; omega⟩

theorem bill_ok (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (length : w.length = CheckWork.numX i) (d : ℕ) :
    let out := withSolver r prime w d R
    out.1 = (execute r prime w d (Quote.canonical A)).1 ∧
    out.2 ≤ allowance H D a z c (F.input x v k).length := by
  have t := trial_ok r prime matchTime time d w
  have h := paid r prime length d (Quote.canonical A)
  exact tally (rowCost (F.input x v k).length + CheckWork.materialTime i w + r.bills.sum)
    (price H i w + (fetchPaths H i w).2)
    (reserve H D a z (F.input x v k).length)
    (((F.input x v k).length+2)^extra (overhead a p.A) z c)
    (trial r prime w d R) (execute r prime w d (Quote.canonical A)) t h

end
end SharpFlow.Advice.Eliminate.Wiring
