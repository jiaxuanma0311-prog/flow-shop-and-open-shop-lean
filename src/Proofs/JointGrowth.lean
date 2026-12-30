import JointPool
namespace FlowShop.CurrentPaths.Joint.Family
open Kernel
noncomputable section
theorem small_growth {P W d : ℕ} (hp : 2 ≤ P) (width : W < 2*P) (depth : d ≤ P^2) :
    (1+W*(1/(P:ℝ)^110))^d ≤ 1+1/(P:ℝ) := by
  let x : ℝ := W*(1/(P:ℝ)^110)
  have p : (1:ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have pos : 0 < (P:ℝ) := by positivity
  have size : 2*P*(d*W) ≤ P^110 := by
    have k : 4 ≤ P^106 := (show 4 ≤ 2^2 by decide).trans
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 106)))
    calc
      _ ≤ 2*P*(P^2*(2*P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul depth width.le)
      _ = 4*P^4 := by ring
      _ ≤ P^106*P^4 := Nat.mul_le_mul_right _ k
      _ = P^110 := by rw [←pow_add]
  have nn : 0 ≤ x := by unfold x; positivity
  have u : x ≤ 1 := by
    have w : W ≤ P^110 := width.le.trans
      ((Nat.mul_le_mul_right _ hp).trans (by rw [←pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)))
    unfold x
    rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast w
  have budget : 2*(P:ℝ)*(d*x) ≤ 1 := by
    unfold x
    rw [←mul_assoc (d:ℝ),←mul_assoc,←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast size
  have first : 1-(d:ℝ)*x ≤ (1-x)^d := by
    have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith only [u]) d
    rw [sub_eq_add_neg (1:ℝ) x]
    linarith only [bern]
  have pair : ((1+x)*(1-x))^d ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr u)) (by linarith only [sq_nonneg x])
  rw [mul_pow] at pair
  have inv : 1 ≤ (1+1/(P:ℝ))*(1-d*x) := by
    apply le_of_mul_le_mul_left _ pos
    have e : (P:ℝ)*(1+1/(P:ℝ)) = P+1 := by field_simp
    rw [←mul_assoc,e]
    linarith only [budget,mul_le_mul_of_nonneg_right p (mul_nonneg (Nat.cast_nonneg d) nn)]
  have h := mul_le_mul_of_nonneg_left first (show 0 ≤ (1+x)^d by positivity)
  change (1+x)^d ≤ _
  linarith only [mul_le_mul_of_nonneg_left inv (show 0 ≤ (1+x)^d by positivity),
    mul_le_mul_of_nonneg_left (h.trans pair) (show 0 ≤ 1+1/(P:ℝ) by positivity)]
end
end FlowShop.CurrentPaths.Joint.Family
