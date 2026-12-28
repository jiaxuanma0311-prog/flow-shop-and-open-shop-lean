import TailParamsSize

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

namespace ArrayPlan

open Quote.Rational

/-- Changing the time annotation changes neither the comparison key nor
    the schedule or objective, even outside the promised rectangles. -/
def annotate (f : Quote.Dense → Answer) (ticks : Quote.Dense → ℕ) (a : Quote.Dense) :=
  { f a with elapsed := ticks a }

theorem same_value (f : Quote.Dense → Answer) (ticks : Quote.Dense → ℕ) (a : Quote.Dense) :
    (solver (annotate f ticks) a).1 = (solver f a).1 := by
  by_cases h : (guard a).1 = true
  · simp only [solver,h,if_true]
    rfl
  · simp [solver,h]

theorem same_physical (f : Quote.Dense → Answer) (ticks : Quote.Dense → ℕ) (s : Quote.Plan) :
    physical (annotate f ticks) s = physical f s := rfl

/-- A separate cost (for example an actual machine-time trace) can
    replace the serialization count. No numerical trace is inferred
    from the mere existence of a polynomial-time program. -/
theorem with_cost {g : W → W} {ticks : Quote.Dense → ℕ} {B d : ℕ}
    (growth : Padding.Growth M) (alg : M.poly g)
    (bound : ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m → Restricted (Quote.read a) m n →
      ticks a ≤ B*(inputBits a+1)^d) :
    RationalProgram M (annotate (measure g) ticks) ∧
      ∃ C e, OutputBound (annotate (measure g) ticks) C e := by
  obtain ⟨alg',C,e,old⟩ := native growth alg
  refine ⟨alg',max B C,max d e,?_⟩
  intro a m n h lo hi valid
  exact ⟨(bound a m n h lo hi valid).trans (Nat.mul_le_mul (le_max_left _ _)
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))),
    (old a m n h lo hi valid).2.trans (Nat.mul_le_mul (le_max_right _ _)
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))⟩

end ArrayPlan
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
