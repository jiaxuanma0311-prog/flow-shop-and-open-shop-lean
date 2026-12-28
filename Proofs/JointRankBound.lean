import JointRank

namespace FlowShop.CurrentPaths.Joint.Cross
open Endpoints Real
open SharpFlow.Advice.Eliminate.Traversal (β)
noncomputable section

theorem rounds_power {P : ℕ} (hp : 2 ≤ P) :
    (P:ℝ)^11 ≤ (2:ℝ)^(rounds β P) := by
  have p : (2:ℝ) ≤ P := by exact_mod_cast hp
  have po : (0:ℝ) < P := by linarith
  have b : 0 < β := by unfold β; positivity
  have c := (div_le_iff₀ b).mp (Nat.le_ceil (100*log P / β))
  have low : 1/2 ≤ log 2 := by
    have x := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div, log_inv] at x
    linarith
  have step : 100*log P ≤ (rounds β P : ℝ)*log 2 :=
    c.trans (mul_le_mul_of_nonneg_left
      (show β ≤ log 2 from le_trans (by norm_num [β] : β ≤ 1/2) low) (Nat.cast_nonneg _))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  norm_num
  linarith [log_nonneg (show (1:ℝ) ≤ P by linarith)]

theorem scale_cost {P d j T : ℕ} {S x : ℝ} (hp : 2 ≤ P) (hd : d ≤ P^2)
    (hj : j < d) (sp : 0 < S) (time : (T:ℝ) ≤ 6*P*S)
    (hx : x ≤ (1/2:ℝ)^(10*P)) :
    3+2*d*((x+d*(2/(P:ℝ)^50))+(x+d*(2/(P:ℝ)^50)+
      (j+1:ℝ)*6*T*(P:ℝ)^6/(2:ℝ)^(rounds β P)/S)+2/(P:ℝ)^6) ≤ 100 := by
  have p : (2:ℝ) ≤ P := by exact_mod_cast hp
  have po : (0:ℝ) < P := by linarith
  have pos : (1:ℝ) ≤ P := by linarith
  have dd : (d:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hd
  have jj : (j+1:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast le_trans hj hd
  have dx : (d:ℝ)*x ≤ 1 := by
    have small : x ≤ 1/(P:ℝ)^10 := by
      apply hx.trans
      rw [one_div,inv_pow,Nat.mul_comm,pow_mul,← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ po.le (by exact_mod_cast (Nat.lt_two_pow_self (n:=P)).le) _
    apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg d)).trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact dd.trans (pow_le_pow_right₀ pos (by decide))
  have noise : (d:ℝ)*(d*(2/(P:ℝ)^50)) ≤ 2 := by
    have u : (d:ℝ)*d ≤ (P:ℝ)^50 :=
      (mul_le_mul dd dd (Nat.cast_nonneg _) (by positivity)).trans
        (by rw [← pow_add]; exact pow_le_pow_right₀ pos (by decide))
    rw [←mul_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have penalty : (d:ℝ)*(2/(P:ℝ)^6) ≤ 2 := by
    have u := dd.trans (pow_le_pow_right₀ pos (by decide : 2 ≤ 6))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have block : (d:ℝ)*((j+1:ℝ)*6*T*(P:ℝ)^6/(2:ℝ)^(rounds β P)/S) ≤ 36 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ sp,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (P:ℝ)^2*((P:ℝ)^2*6*(6*P*S)*(P:ℝ)^6) := by
        exact mul_le_mul dd (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right jj (by norm_num)) time
            (by positivity) (by positivity)) (by positivity)) (by positivity) (by positivity)
      _ = 36*S*(P:ℝ)^11 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rounds_power hp) (by positivity)
  linarith only [dx,noise,penalty,block]

end
end FlowShop.CurrentPaths.Joint.Cross
