import RunOpenDense

/-! Apply the same integer solver interface as in OpenCost. In the
    sparse version the formula is indexed by m variables and n+1
    clauses. The polynomial below includes all occurrence-map scans. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work

variable (i j k : Cl n → Var m)

def classify (solve : Dense → Timed Nat) : Timed Bool :=
  let input := emit i j k
  let answer := solve input.1
  (decide (answer.1 < 8),input.2+answer.2+1)

def costBound (m n c d : Nat) :=
  budgetNodes m n + c * (3*nodeBound m n + 1)^d + 1

theorem solver {solve : Dense → Timed Nat} {a b c d : Nat}
    (ok : Approx solve a b) (strict : 3*a < 4*b)
    (fast : SolverBound solve c d) :
    ((classify i j k solve).1 = true ↔ Sat i j k) ∧
    (classify i j k solve).2 ≤ costBound m n c d := by
  obtain ⟨eq,budget⟩ := emit_spec i j k
  constructor
  · simp only [classify,eq,decide_eq_true_eq]
    obtain ⟨⟨s,h⟩,ratio⟩ := ok _ _ (balanced i j k)
    exact approximation_test i j k h ratio strict
  · have size := Nat.add_le_add_right (indices_size i j k).2 1
    have call := Nat.le_trans (fast _ _ (balanced i j k))
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left size d))
    rw [←eq] at call
    exact Nat.add_le_add_right (Nat.add_le_add budget call) 1

#print axioms solver

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
