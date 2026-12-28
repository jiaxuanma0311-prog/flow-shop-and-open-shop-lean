import JointPaidAction
import JointAdjExternal
import RouteMatchingSolverRational

namespace SharpFlow.Advice.Eliminate.Wiring
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Literature Closing Closing.FromSAT
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {p : Parameters} {a z d C e : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)
    {f : Quote.Dense → Quote.Rational.Answer} (start : Quote.Plan)

/-- Keep the program obligation as a visible implication. Polynomial
bounds on scalar charges alone do not prove membership in P. -/
theorem finite_reduction {I : Type} {P : Set Bits → Prop} {access : I → ℕ → Ordered.Access}
    (lib : Ordered.CircuitLiterature P access)
    (budget : Quote.Rational.OutputBound f C e)
    (pos : ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m → Restricted (Quote.read a) m n →
      0 < (f a).denominator)
    (fit : Fits 501 100 d) (feasible : Feasible (Quote.Rational.physical f start))
    (j : Scale) (N : ℕ) :
    let run := paidAction H Q ds ok hz d (2*N) (Quote.Rational.solver f)
    Counterexample (Quote.Rational.physical f start) j N (1/(Den p a z d:ℝ)) ∨
    ((∃ k, ∀ x, (run x).2 ≤ (x.length+2)^k) ∧
     (P {x | (run x).1 = true} →
       ∃ i, Ordered.Describes (access i) (fun x => (run x).1) ∧
         Invoice.Solves (Ordered.emit (Ordered.tableFor (access i))))) := by
  intro run
  obtain ⟨matched,fast⟩ := Quote.Rational.from_dense start budget pos
  rcases reduction H Q ds ok hz matched fast fit feasible j N with bad | h
  · exact Or.inl bad
  obtain ⟨k,time⟩ := polynomial_action H Q ds ok hz matched fast (2*N)
  refine Or.inr ⟨⟨k,time d⟩,fun inP => ?_⟩
  have step : Transfer (fun x => (run x).1) := by
    have same : (fun x => (run x).1) = action H Q ds ok hz d (2*N) (Quote.Rational.solver f) := by
      funext x
      unfold run
      rw [paid_eq]
    rw [same]
    exact h.2.2
  exact Ordered.use_circuits lib inP rfl step

end SharpFlow.Advice.Eliminate.Wiring
