import TailParamsCore
import UniformWorkPricing

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing Closing.FromSAT Traversal
open FlowShop.Game.Projection.Bundle.Apply
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork SharpFlow.Tests.Ports.Numbered
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5200

/-- The choices a, z and d precede the algorithm as well as its
    polynomial bound, its approximation scale and the size cutoff. -/
theorem select (p : Parameters) {I : Type*} (A : I → Algorithm) (allowed : I → Prop)
    (feasible : ∀ i, allowed i → Feasible (A i))
    (bad : ∀ {a z d : ℕ}, p.Fits a → 1024*a ≤ z → Fits 501 100 d →
      ∀ i, allowed i → ∀ j N, Violation (A i) j N (1/(Den p a z d:ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, allowed i → ∀ j, Tail (A i) j c := by
  obtain ⟨a,z,d,ok,hz,fit,pos⟩ := constants p
  exact ⟨_,mul_pos pos (Real.log_pos (by norm_num : (1:ℝ) < 2)),fun i h j =>
    tail_of_violation (feasible i h) pos (bad ok hz fit i h j)⟩

variable {D : Class} (M : Native D)

/-- The program need only have the prescribed behavior on the
    restricted family. Its polynomial exponents can depend on it. -/
def Admissible (f : Quote.Dense → Quote.Rational.Answer) (start : Quote.Plan) : Prop :=
  (∃ C e, Quote.Rational.OutputBound f C e) ∧ RationalProgram M f ∧
  Positive f ∧ Feasible (Quote.Rational.physical f start)

def UniformTails (M : Native D) := ∃ c : ℝ, 0 < c ∧
    ∀ f start, Admissible M f start → ∀ j, Tail (Quote.Rational.physical f start) j c

theorem uniform_tails (p : Parameters)
    (bad : ∀ {a z d : ℕ}, p.Fits a → 1024*a ≤ z → Fits 501 100 d →
      ∀ {f : Quote.Dense → Quote.Rational.Answer} {C e : ℕ} (start : Quote.Plan),
      Quote.Rational.OutputBound f C e → RationalProgram M f → Positive f →
      Feasible (Quote.Rational.physical f start) →
      ∀ j N, Violation (Quote.Rational.physical f start) j N (1/(Den p a z d:ℝ))) :
    UniformTails M := by
  let I := (Quote.Dense → Quote.Rational.Answer) × Quote.Plan
  have all := select p (fun i : I => Quote.Rational.physical i.1 i.2)
    (fun i => Admissible M i.1 i.2) (fun _ h => h.2.2.2)
  obtain ⟨c,pos,witness⟩ := all (by
    rintro a z d ok hz fit ⟨f,start⟩ ⟨⟨C,e,budget⟩,alg,positive,feasible⟩
    exact bad ok hz fit start budget alg positive feasible)
  exact ⟨c,pos,fun f start => witness (f,start)⟩

#print axioms uniform_tails
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
