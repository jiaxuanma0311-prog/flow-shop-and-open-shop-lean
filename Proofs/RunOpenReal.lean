import OpenReal
import RunOpenTheorem

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

variable (i j k : Cl n → Var m)

theorem real_reduction :
    Balanced (indices i j k) (makeSquare i j k) ∧
    (indices i j k).length ≤ 9*m + 813*(n+1) ∧
    (Sat i j k → RealBest (makeSquare i j k) 6) ∧
    (¬ Sat i j k → RealBest (makeSquare i j k) 8) := by
  refine ⟨balanced i j k,(linear_reduction i j k).2.1,?_,?_⟩
  · intro h
    simpa using real_best (by decide : 0 < 6) ((built_optimum i j k).1 h)
  · intro h
    simpa using real_best (by decide : 0 < 8) ((built_optimum i j k).2 h)

theorem real_approximation_test {ρ T : ℝ} {s}
    (feasible : RealSchedule (makeSquare i j k) T s)
    (bound : ∀ t, RealBest (makeSquare i j k) t → T ≤ ρ * t)
    (strict : ρ < 4 / 3) : T < 8 ↔ Sat i j k := by
  have both := (real_reduction i j k).2.2
  constructor
  · intro lt
    by_contra unsat
    exact (not_le_of_gt lt) ((both.2 unsat).2 _ _ feasible)
  · intro sat
    have b := bound 6 (both.1 sat)
    linarith


theorem real_linear (h : Reduced i j k) :
    Balanced (indices i j k) (makeSquare i j k) ∧
    (indices i j k).length ≤ 840*(n+1) ∧
    (Sat i j k → RealBest (makeSquare i j k) 6) ∧
    (¬ Sat i j k → RealBest (makeSquare i j k) 8) :=
  ⟨balanced i j k,dimension_reduced i j k h,(real_reduction i j k).2.2⟩

#print axioms real_linear
#print axioms real_approximation_test

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
