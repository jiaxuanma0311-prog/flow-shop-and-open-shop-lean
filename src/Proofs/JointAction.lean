import JointCut
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000
variable {i k q a z d L : ℕ} {F : Formula} {x v w : Bits}
    {p : Parameters} {A : Algorithm} {j : Scale}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

open SharpFlow.Tests.Ports.Numbered
variable {R : Quote.Solver} {c : ℕ}



def action (d L : ℕ) (R : Quote.Solver) :=
  dispatch format CheckWork.run (fun n y u => (decideRow H Q ds ok hz d L R n y u).1)

theorem action_eq (matchTime : Quote.Matches R A) (time : Quote.Timed R c) (d L : ℕ) :
    action H Q ds ok hz d L R = program H Q ds ok hz d L (Quote.canonical A) := by
  have eq : (fun n y u => (decideRow H Q ds ok hz d L R n y u).1) =
      checkedLookup (cutoff p a z L) (mainBranch H Q ds ok hz d L (Quote.canonical A)) :=
    funext fun n => funext fun y => funext fun u =>
      (row_bound H Q ds ok hz matchTime time d L n y u).1
  unfold action
  rw [eq]
  rfl

theorem action_spec (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d))
    (good : ValidTable format CheckWork.run (Prime.row (F.input x v k).length) w) :
    let q := (F.input x v k).length
    action H Q ds ok hz d L R (word false q [] (F.input x v k ++ w)) = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  rw [action_eq H Q ds ok hz matchTime time]
  exact correct H Q ds ok hz fit (Quote.lift quality) good

theorem standard (matchTime : Quote.Matches R A) (time : Quote.Timed R c)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d))
    {C : ℕ → Net Port} {e : ℕ}
    (eval : Evaluates C (action H Q ds ok hz d L R))
    (size : ∀ n, (C n).size ≤ (n+2)^e)
    {ticks : ℕ → ℕ} (gen : CheckWork.Small ticks) :
    StandardCNF C ticks := by
  rw [action_eq H Q ds ok hz matchTime time] at eval
  exact natural C ticks (program_searches H Q ds ok hz fit (Quote.lift quality) eval size gen)

end
end SharpFlow.Advice.Eliminate.Wiring
