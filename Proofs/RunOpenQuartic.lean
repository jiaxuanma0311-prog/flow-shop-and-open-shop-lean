import RunOpenMonotone

/-! A degree-four accounting bound for the actual matrix emission,
    including repeated list scans. The formula has random access to
    its literals. The bound is in visits to bounded-size records. -/

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


theorem quartic (m n : Nat) : budgetNodes m n ≤ 872*(nodeBound m n)^4 := by
  let x := nodeBound m n
  have u : m ≤ x := by unfold x nodeBound; omega
  have v : total n ≤ x := by unfold x nodeBound total; omega
  have w : n+1 ≤ x := by unfold x nodeBound; omega
  have p : 0 < x := by omega
  calc
    _ ≤ x*(264*x+10)+2*x+x+10*x+(x*(81*x+35)+4*x)+3*x+3*x*(3*x)+
        3*x*(3*x*(loadBudget (4*x)+1)+1) := by
      unfold budgetNodes
      dsimp only
      gcongr
    _ = 288*x^4+144*x^3+372*x^2+68*x := by unfold loadBudget; ring
    _ ≤ 288*x^4+144*x^4+372*x^4+68*x^4 := by
      have p₁ : x ≤ x^4 := by simpa using (Nat.pow_le_pow_right p (by decide : 1 ≤ 4))
      have p₂ := Nat.pow_le_pow_right p (by decide : 2 ≤ 4)
      have p₃ := Nat.pow_le_pow_right p (by decide : 3 ≤ 4)
      omega
    _ = _ := by change _ = 872*x^4; ring

theorem monotone_work (i j k : Cl n → Var m) (used : Reduced i j k) :
    (emit i j k).2 ≤ 872*(280*(n+1))^4 := by
  have size := reduced_size i j k used
  have b : nodeBound m n ≤ 280*(n+1) := by unfold total at size; unfold nodeBound; omega
  exact Nat.le_trans (emit_spec i j k).2
    (Nat.le_trans (quartic m n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 4)))

theorem cnf_work (i j k : Cl n → Literal m) :
    (fromFormula i j k).2 ≤ 872*(1096*(m+n+1))^4 := by
  have b : nodeBound (dimensions m n).1 (dimensions m n).2 ≤ 1096*(m+n+1) := by
    unfold dimensions nodeBound
    dsimp only
    omega
  exact Nat.le_trans (cnf_output i j k).2
    (Nat.le_trans (quartic _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 4)))

#print axioms monotone_work
#print axioms cnf_work

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
