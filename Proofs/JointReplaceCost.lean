import JointRemoval
import SeedExistDepth
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Forest Records
noncomputable section

theorem error_cost {P d : ℕ} (hp : 2 ≤ P) (hd : d ≤ P^2) {x : ℝ}
    (hx : x ≤ (1/2:ℝ)^(10*P)) :
    err d (1/(P:ℝ)^100) (x+d*(2/(P:ℝ)^50)) ≤ 1 := by
  have p : (2:ℝ) ≤ P := by exact_mod_cast hp
  have po : (0:ℝ) < P := by linarith
  have pos : (1:ℝ) ≤ P := by linarith
  have dd : (d:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hd
  have r : x ≤ 1/(P:ℝ)^10 := by
    apply hx.trans
    rw [one_div,inv_pow,Nat.mul_comm,pow_mul,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ po.le (by exact_mod_cast (Nat.lt_two_pow_self (n:=P)).le) _
  have t (n : ℕ) (h : 12 ≤ n) : d*(2/(P:ℝ)^n) ≤ 2/(P:ℝ)^10 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have t : (d:ℝ)*(P:ℝ)^10 ≤ (P:ℝ)^n :=
      (mul_le_mul_of_nonneg_right dd (by positivity : 0 ≤ (P:ℝ)^10)).trans
        (by rw [←pow_add]; exact pow_le_pow_right₀ pos h)
    linarith
  unfold err
  have le : (d:ℝ)*(2*(1/(P:ℝ)^100))+(x+d*(2/(P:ℝ)^50)) ≤ 5/(P:ℝ)^10 := by
    rw [← mul_div_assoc,mul_one]
    apply (add_le_add (t 100 (by decide)) (add_le_add r (t 50 (by decide)))).trans
    rw [← add_div,← add_div]
    norm_num
  apply (mul_le_mul_of_nonneg_left le (show 0 ≤ 12*(d:ℝ) by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have big : (60:ℝ) ≤ (P:ℝ)^8 := by
    exact le_trans (by norm_num : (60:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) p _)
  rw [pow_add (P:ℝ) 2 8]
  linarith [mul_le_mul_of_nonneg_left big (sq_nonneg (P:ℝ))]

theorem replace_reads {Y : Type} {T : ℕ} (a : Sample Y T) {P m : ℕ} (hp : 2 ≤ P)
    (depth : a.d = depthFactor m * P) (hd : a.d ≤ P^2) (hj : a.j < 2*m*P) (hk : a.k < P)
    (eta : a.cfg.η = 1/(P:ℝ)^100) (small : a.cfg.β ≤ 1/4)
    (H : Bins T) : C a small H ≤ readsC a H + 1 := by
  have h : (0:ℝ) < P := by positivity
  have v : a.cfg.η ≤ (2/(P:ℝ)^50)^2/2 := by
    rw [eta,div_pow,←pow_mul,show 50*2 = (100:ℕ) by decide]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0:ℝ) < (P:ℝ)^100 by positivity]
  apply (removal a small (by positivity) v H).trans
  rw [eta]
  exact add_le_add le_rfl (error_cost hp hd (by rw [depth];exact truncation hj hk))
end
end FlowShop.CurrentPaths.Joint.Endpoints
