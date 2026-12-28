import JointDyadic
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Forest Records Real
noncomputable section
variable {T P : ℕ} {Z : Type}
def rounds (β : ℝ) (P : ℕ) := ⌈100 * log P / β⌉₊
theorem terminal (a : Sample Z T) (small : a.cfg.β ≤ 1/4)
    (bp : 0 < a.cfg.β) (hp : 2 ≤ P) (size : a.d ≤ P^2) (H : Bins T) :
    (1-a.cfg.β/4)^rounds a.cfg.β P * Y a small H ≤ 1 := by
  have p : (2:ℝ) ≤ P := by exact_mod_cast hp
  have pp : 0 < (P:ℝ) := by linarith
  have e : (1-a.cfg.β/4)^rounds a.cfg.β P ≤ ((P:ℝ)^25)⁻¹ := by
    have r := (div_le_iff₀ bp).mp (Nat.le_ceil (100*log P / a.cfg.β))
    calc
      _ ≤ (exp (-(a.cfg.β/4)))^rounds a.cfg.β P :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(a.cfg.β/4))]) _
      _ ≤ exp (-(25 * log P)) := by
        rw [← exp_nat_mul,exp_le_exp]; unfold rounds; linarith
      _ = _ := by rw [exp_neg,show 25*log P = log ((P:ℝ)^25) by rw [log_pow]; norm_num, exp_log (by positivity)]
  have v : Y a small H ≤ (P:ℝ)^25 := by
    have h : (a.d:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast size
    have m : 4 ≤ (P:ℝ)^2 := by nlinarith
    calc
      _ ≤ 2*((a.d:ℝ)+1) := (avg_bounds a small H).2.1
      _ ≤ ((P:ℝ)^2)^2 := by nlinarith
      _ ≤ (P:ℝ)^25 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
  exact (mul_le_mul e v (avg_bounds a small H).1 (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))
end
end FlowShop.CurrentPaths.Joint.Endpoints
