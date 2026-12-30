import Chi
namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.Entropy Real Finset
noncomputable section
set_option maxHeartbeats 520000

theorem symmetric_mgf {t : ℝ} (ht : |t| ≤ 1) :
    exp t + exp (-t) ≤ 2*exp (t^2/2) := by
  have side (x : ℝ) (hx : |x| ≤ 1) :
      exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4*(5/(24*4)) := by
    have e := (abs_le.mp (exp_bound hx (by decide : 0 < 4))).2
    rw [Even.pow_abs (by decide : Even 4)] at e
    norm_num [sum_range_succ, Nat.factorial] at e
    linarith
  have lower : (1+t^2/4)^2 ≤ exp (t^2/2) := by
    rw [show t^2/2=2*(t^2/4) by ring,two_mul (t^2/4),exp_add,←pow_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (t^2/4)]) 2
  linarith [side t ht,side (-t) (by rwa [abs_neg]),show 0 ≤ t^4 by positivity]

/-- Sharp binary Pinsker, with natural logs and unnormalised masses. -/
theorem binary_pinsker {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    χ x y ≤ 2 * fork x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · rw [χ,←h,div_zero]
    exact mul_nonneg (by norm_num) (fork_nn hx hy)
  let t := (x-y)/(x+y)
  have ht : |t| ≤ 1 := by
    rw [show t=(x-y)/(x+y) by rfl,abs_div,abs_of_pos h,div_le_one h]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have c : 0 < (x+y)/2 := by positivity
  have l := weighted_tangent hx c (exp_pos t) (exp_pos (t^2/2))
  have r := weighted_tangent hy c (exp_pos (-t)) (exp_pos (t^2/2))
  rw [log_exp,log_exp] at l r
  have mgf := (div_le_iff₀ (exp_pos (t^2/2))).mpr (symmetric_mgf ht)
  have m := mul_le_mul_of_nonneg_left mgf c.le
  rw [add_div (exp t),mul_add,←mul_div_assoc,←mul_div_assoc] at m
  have a : χ x y = 2*(x*(t-t^2/2)+y*(-t-t^2/2)) := by
    unfold χ t
    field_simp
    ring
  rw [fork_mean h,a]
  unfold term
  linarith

#print axioms binary_pinsker

end
end FinalT2.Path.Slots

