import JointMeter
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




/-- A conditional simulation result. Size and construction of circuits
must both be justified to conclude polynomial-time solvability. -/
def Transfer (f : Bits → Bool) :=
  ∀ (C : ℕ → Net Port) (e : ℕ) (time : ℕ → ℕ),
    Evaluates C f → (∀ n, (C n).size ≤ (n+2)^e) → CheckWork.Small time →
    Covered C time ∧ StandardCNF C time

theorem transferred (matched : Quote.Matches R A) (fast : Quote.Timed R c)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d)) :
    Transfer (action H Q ds ok hz d L R) := by
  intro C e t eq size gen
  rw [action_eq H Q ds ok hz matched fast] at eq
  have covered := program_searches H Q ds ok hz fit (Quote.lift quality) eq size gen
  exact ⟨covered,natural C t covered⟩

theorem reduction (matched : Quote.Matches R A) (fast : Quote.Timed R c)
    (fit : Fits 501 100 d) (feasible : Feasible A) (j : Scale) (N : ℕ) :
    Counterexample A j N (1/(Den p a z d:ℝ)) ∨
    ((∃ e, ∀ s, meter H Q ds ok hz d (2*N) R s ≤ (s.length+2)^e) ∧
      (∀ (F : Formula) (x v : Bits) (k : ℕ) (w : Bits),
        ValidTable format CheckWork.run (Prime.row (F.input x v k).length) w →
        (action H Q ds ok hz d (2*N) R
          (word false (F.input x v k).length [] (F.input x v k ++ w)) = true ↔
        ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true)) ∧
      Transfer (action H Q ds ok hz d (2*N) R)) := by
  by_cases good : Guarantees A j (2*N) 1 (Den p a z d)
  · obtain ⟨e,fee⟩ := calls H Q ds ok hz matched fast (2*N)
    refine Or.inr ⟨⟨e,fee d⟩,?_,transferred H Q ds ok hz matched fast fit good⟩
    intro F x v k w check
    exact action_spec H Q ds ok hz matched fast fit good check
  have pos : 0 < Den p a z d := positive_denominator _ _ _ _ (by have := fit.1;omega)
  exact Or.inl (bad_input feasible pos good)
end
end SharpFlow.Advice.Eliminate.Wiring
