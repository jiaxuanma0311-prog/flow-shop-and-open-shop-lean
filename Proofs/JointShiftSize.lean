import JointPolicies
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Real
noncomputable section
theorem cube {p : ℝ} (hp : 0 < p) (l : 0 ≤ log p) :
    (log p)^3 ≤ 216*√p := by
  have z : log p / 6 ≤ exp (log p / 6) := by linarith [add_one_le_exp (log p / 6)]
  have eq : exp (log p / 6)^3 = √p := by
    rw [←exp_nat_mul]
    norm_num
    have a : exp (3*(log p / 6))^2 = p := by
      rw [← exp_nat_mul, Nat.cast_ofNat,show (2:ℝ)*(3*(log p/6)) = log p by ring,exp_log hp]
    exact (Real.sqrt_sq (exp_pos _).le).symm.trans (congrArg Real.sqrt a)
  rw [←eq]
  linarith [pow_le_pow_left₀ (by positivity) z 3]
def mult (b : ℕ) := (2:ℝ)^b*3*(100/(1/(2:ℝ)^b)+1)
def threshold (b : ℕ) := ⌈exp (13 + 1728*mult b)⌉₊

theorem small_shift {P b : ℕ} (big : threshold b ≤ P) :
    √(P:ℝ) * ((↑(2^b*(3*rounds (1/(2:ℝ)^b) P):ℕ):ℝ)*log (13*P)) ≤ P/4 := by
  have pos : 0 < mult b := by unfold mult; positivity
  have low : exp (13 + 1728*mult b) ≤ P :=
    (Nat.le_ceil _).trans (by exact_mod_cast big)
  have p : 0 < (P:ℝ) := lt_of_lt_of_le (exp_pos _) low
  have y := log_le_log (exp_pos _) low
  rw [log_exp] at y
  have l : 0 ≤ log P := by linarith
  have a : (rounds (1/(2:ℝ)^b) P:ℝ) ≤ (100/(1/(2:ℝ)^b)+1)*log P := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*log P/(1/(2:ℝ)^b))).le.trans ?_
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  have size : (↑(2^b*(3*rounds (1/(2:ℝ)^b) P):ℕ):ℝ) ≤ mult b * log P := by
    push_cast
    unfold mult
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by norm_num)) (by positivity)
  have log13 : log (13*P) ≤ 2*log P := by
    rw [log_mul (by norm_num) p.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  have small : mult b * log P * (2 * log P) ≤ √(P:ℝ)/4 := by
    linarith [cube p l, mul_le_mul_of_nonneg_right y (sq_nonneg (log P)),sq_nonneg (log P)]
  have bound := mul_le_mul_of_nonneg_left log13
    (Nat.cast_nonneg (α:=ℝ) (2^b*(3*rounds (1/(2:ℝ)^b) P)))
  apply (mul_le_mul_of_nonneg_left
    (bound.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans small))
    (Real.sqrt_nonneg _)).trans
  rw [← mul_div_assoc,Real.mul_self_sqrt p.le]
end
end FlowShop.CurrentPaths.Joint.Orders
