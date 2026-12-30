import RunOpenFormula
import RunOpenReal

/-! The real-valued test uses only a final comparison with eight.
    No approximation algorithm or complexity separation is postulated:
    the implication holds for any solver satisfying the stated bounds. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work

variable (i j k : Cl n → Literal m)
local notation "s₁" => x₁ i
local notation "s₂" => x₂ j k
local notation "s₃" => x₃ m n

theorem theorem4 :
    let xs := indices s₁ s₂ s₃
    let A := makeSquare s₁ s₂ s₃
    Balanced xs A ∧ xs.length ≤ 840*(m+3*n+4) ∧
    (fromFormula i j k).1 = materialize xs A ∧
    (fromFormula i j k).2 ≤ budgetNodes (dimensions m n).1 (dimensions m n).2 ∧
    (Satisfiable i j k → RealBest A 6) ∧
    (¬ Satisfiable i j k → RealBest A 8) := by
  obtain ⟨bal,_,yes,no⟩ := real_reduction s₁ s₂ s₃
  obtain ⟨out,b⟩ := cnf_output i j k
  exact ⟨bal,cnf_size i j k,out,b,fun sat => yes ((reduce i j k).mpr sat),
    fun miss => no (fun h => miss ((reduce i j k).mp h))⟩

def RealApprox (solve : Dense → Timed ℝ) (ρ : ℝ) (c d : Nat) :=
  ∀ xs A, Balanced xs A →
    let u := solve (materialize xs A)
    (∃ s, RealSchedule A u.1 s) ∧ (∀ t, RealBest A t → u.1 ≤ ρ*t) ∧
      u.2 ≤ c * (xs.length+1)^d

noncomputable def realTest (solve : Dense → Timed ℝ) : Timed Bool :=
  let z := fromFormula i j k
  let u := solve z.1
  (decide (u.1 < 8),z.2+u.2+1)

theorem real_test {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (alg : RealApprox solve ρ c d) (strict : ρ < 4/3) :
    ((realTest i j k solve).1 = true ↔ Satisfiable i j k) ∧
    (realTest i j k solve).2 ≤ costBound (dimensions m n).1 (dimensions m n).2 c d := by
  obtain ⟨eq,budget⟩ := cnf_output i j k
  obtain ⟨⟨s,h⟩,ratio,cost⟩ := alg _ _ (balanced s₁ s₂ s₃)
  constructor
  · simp only [realTest,eq,decide_eq_true_eq]
    exact (real_approximation_test s₁ s₂ s₃ h ratio strict).trans (reduce i j k)
  · have size := Nat.add_le_add_right (indices_size s₁ s₂ s₃).2 1
    have call := Nat.le_trans cost (Nat.mul_le_mul_left c (Nat.pow_le_pow_left size d))
    rw [← eq] at call
    exact Nat.add_le_add_right (Nat.add_le_add budget call) 1

#print axioms theorem4
#print axioms real_test

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
