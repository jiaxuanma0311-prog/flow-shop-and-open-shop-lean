import JointConcrete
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


/-- The two calls use different tags on a single Boolean function. -/
def program (d L : ℕ) (A : Algorithm) : Bits → Bool :=
  circuitInput (cutoff p a z L) (mainBranch H Q ds ok hz d L A)

theorem correct (fit : Fits 501 100 d)
    (quality : Guarantees A j L 1 (Den p a z d))
    (good : ValidTable format CheckWork.run (Prime.row (F.input x v k).length) w) :
    let q := (F.input x v k).length
    program H Q ds ok hz d L A (word false q [] (F.input x v k ++ w)) = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true :=
  agreed (main_ok H Q ds ok hz fit quality) F x v k w good

theorem program_searches (fit : Fits 501 100 d)
    (quality : Guarantees A j L 1 (Den p a z d))
    {C : ℕ → Net Port} {e : ℕ}
    (eval : Evaluates C (program H Q ds ok hz d L A))
    (size : ∀ n, (C n).size ≤ (n+2)^e)
    {time : ℕ → ℕ} (gen : CheckWork.Small time) :
    Covered C time :=
  two_searches eval (main_ok H Q ds ok hz fit quality) size gen

/-- A semantic consequence of circuit simulation, not an assertion
that arbitrary polynomial-size circuits have uniform constructors. -/
theorem alternative (fit : Fits 501 100 d) (feasible : Feasible A)
    (j : Scale) (N : ℕ) :
    Counterexample A j N (1/(Den p a z d:ℝ)) ∨
    ∀ (C : ℕ → Net Port) (e : ℕ),
      Evaluates C (program H Q ds ok hz d (2*N) A) →
      (∀ n, (C n).size ≤ (n+2)^e) →
      ∀ time, CheckWork.Small time → Covered C time := by
  by_cases good : Guarantees A j (2*N) 1 (Den p a z d)
  · exact Or.inr (fun _ _ ev size _ gen =>
      program_searches H Q ds ok hz fit good ev size gen)
  have pos : 0 < Den p a z d := positive_denominator _ _ _ _ (by have := fit.1; omega)
  exact Or.inl (bad_input feasible pos good)

end
end SharpFlow.Advice.Eliminate.Wiring
