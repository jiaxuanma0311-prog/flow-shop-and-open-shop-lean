import JointRankBound
import JointProfilesBounds

namespace FlowShop.CurrentPaths.Joint.Survival
open Forest Endpoints Real
open SharpFlow.Advice.Eliminate.Traversal (β)
noncomputable section

def extra (η q g H : ℝ) (n : ℕ) (x : ℝ) :=
  (n:ℝ)*(2*g+H*(2*(n*(2*η))+x+2*(q*x+1/q)))

private theorem dyadic_floor (c : Config) (n : ℕ) :
    (2:ℝ)^exponent c n ≤ Forest.cap c n := by
  have one : 1 ≤ Forest.cap c n := by
    rw [cap_power]
    exact one_le_pow₀ (by linarith [c.lo])
  have pos := (Nat.one_le_floor_iff _).mpr one
  have first : (2:ℝ)^exponent c n ≤ (⌊Forest.cap c n⌋₊:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊Forest.cap c n⌋₊ ≠ 0)
  exact first.trans (Nat.floor_le (positive c n).le)

theorem exp_cost (c : Config) (small : c.β ≤ 1/4) (j r : ℕ) :
    let h := exponent c (j+1)-r
    h ≠ 0 → (2:ℝ)^h / Forest.cap c j ≤ 2/(2:ℝ)^r := by
  intro h nz
  rw [div_le_div_iff₀ (positive c j) (by positivity),←pow_add]
  rw [show h+r = exponent c (j+1) by unfold h at *;omega]
  apply (dyadic_floor _ _).trans
  rw [Forest.cap]
  exact mul_le_mul_of_nonneg_right (by linarith) (positive _ _).le

theorem exp_cost_next (c : Config) (small : c.β ≤ 1/4) (j r : ℕ) :
    let h := exponent c (j+1)-r
    h ≠ 0 → (2:ℝ)^h / Forest.cap c (j+1) ≤ 2/(2:ℝ)^r := by
  intro h nz
  have le : Forest.cap c j ≤ Forest.cap c (j+1) := by
    rw [Forest.cap]
    exact le_mul_of_one_le_left (positive _ _).le (by linarith [c.lo])
  exact (div_le_div_of_nonneg_left (by positivity) (positive _ _ ) le).trans
    (exp_cost c small j r nz)

private theorem log_cap {P : ℕ} {S : ℝ} (hp : 2 ≤ P)
    (sp : 0 < S) (high : S ≤ (4:ℝ)^P) :
    Real.log (1+S) ≤ 4*P := by
  have h : (1:ℝ) ≤ 4^P := one_le_pow₀ (by norm_num)
  have lim : (1+S) ≤ 2*(4:ℝ)^P := by linarith
  apply (log_le_log (by positivity) lim).trans
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have m := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (α:=ℝ) P)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show (2:ℝ) ≤ P by exact_mod_cast hp]

private theorem scalar_cost {P d : ℕ} {S y : ℝ} (hp : 2 ≤ P) (bound : d ≤ P^2)
    (sp : 0 < S) (high : S ≤ (4:ℝ)^P)
    (hy : y ≤ (1/2:ℝ)^(10*P)) :
    extra (1/(P:ℝ)^100) ((P:ℝ)^6) (8*(1+Real.log (1+S))/(2:ℝ)^(rounds β P))
      (Real.log (1+S)) d (y+d*(2/(P:ℝ)^50)) ≤ 500 := by
  have p : (2:ℝ) ≤ P := by exact_mod_cast hp
  have po : (0:ℝ) < P := by linarith
  have pos : (1:ℝ) ≤ P := by linarith
  have dd : (d:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast bound
  have r : y ≤ 1/(P:ℝ)^10 := by
    apply hy.trans
    rw [one_div,inv_pow,Nat.mul_comm,pow_mul,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ po.le (by exact_mod_cast (Nat.lt_two_pow_self (n:=P)).le) _
  have t (n : ℕ) (h : 12 ≤ n) : d*(2/(P:ℝ)^n) ≤ 2/(P:ℝ)^10 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have u : (d:ℝ)*(P:ℝ)^10 ≤ (P:ℝ)^n :=
      (mul_le_mul_of_nonneg_right dd (by positivity : 0 ≤ (P:ℝ)^10)).trans
        (by rw [←pow_add]; exact pow_le_pow_right₀ pos h)
    linarith
  let x := y+d*(2/(P:ℝ)^50)
  have short : x ≤ 3/(P:ℝ)^10 := by
    apply (add_le_add r (t 50 (by decide))).trans
    rw [←add_div]; norm_num
  have large (b : ℝ) (bn : 0 ≤ b) (n : ℕ) (hn : 4 ≤ n) :
      b/(P:ℝ)^n ≤ b/(P:ℝ)^4 :=
    div_le_div_of_nonneg_left bn (by positivity) (pow_le_pow_right₀ pos hn)
  have term : (P:ℝ)^6 * x ≤ 3/(P:ℝ)^4 := by
    apply (mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ (P:ℝ)^6)).trans
    rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (P:ℝ)^10 = (P:ℝ)^6*P^4 by rw [←pow_add]]
    exact le_of_eq (by ring)
  have err : 2*(d*(2*(1/(P:ℝ)^100)))+x+2*((P:ℝ)^6*x+1/(P:ℝ)^6) ≤
      15/(P:ℝ)^4 := by
    rw [←mul_div_assoc,mul_one]
    have low := (t 100 (by decide)).trans (large 2 (by norm_num) 10 (by decide))
    have xs := short.trans (large 3 (by norm_num) 10 (by decide))
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 2)) xs)
      (mul_le_mul_of_nonneg_left (add_le_add term (large 1 (by norm_num) 6 (by decide)))
        (by norm_num : (0:ℝ) ≤ 2))).trans
    exact le_of_eq (by ring)
  have h := log_cap hp sp high
  have hn : 0 ≤ Real.log (1+S) := log_nonneg (by linarith)
  have first : (d:ℝ)*(2*(8*(1+Real.log (1+S))/(2:ℝ)^(rounds β P))) ≤ 80 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (P:ℝ)^2 * (2*(8*(5*P))) := mul_le_mul dd
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith) (by norm_num)) (by norm_num)) (by positivity) (by positivity)
      _ = 80*(P:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ pos (by decide : 3 ≤ 11)).trans (Cross.rounds_power hp)) (by norm_num)
  have dh : (d:ℝ)*Real.log (1+S) ≤ 4*(P:ℝ)^3 := by
    exact (mul_le_mul dd h hn (by positivity)).trans_eq (by ring)
  have second : (d:ℝ)*Real.log (1+S)*(2*(d*(2*(1/(P:ℝ)^100)))+x+
       2*((P:ℝ)^6*x+1/(P:ℝ)^6)) ≤ 60 := by
    apply (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (d:ℝ)*Real.log (1+S))).trans
    apply (mul_le_mul_of_nonneg_right dh (by positivity : 0 ≤ 15/(P:ℝ)^4)).trans
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ pos (by decide : 3 ≤ 4)]
  unfold extra
  rw [mul_add,←mul_assoc (d:ℝ) (Real.log (1+S))]
  exact (add_le_add first second).trans (by norm_num)

theorem cheap {P d j k m : ℕ} {S : ℝ} (hp : 2 ≤ P) (hd : d = depthFactor m * P)
    (bound : d ≤ P^2) (hj : j < 2*m*P) (hk : k < P)
    (sp : 0 < S) (high : S ≤ (4:ℝ)^P) :
    extra (1/(P:ℝ)^100) ((P:ℝ)^6) (8*(1+Real.log (1+S))/(2:ℝ)^(rounds β P))
      (Real.log (1+S)) d (tail d (j+k)+d*(2/(P:ℝ)^50)) ≤ 500 := by
  exact scalar_cost hp bound sp high (by rw [hd];exact truncation hj hk)

end
end FlowShop.CurrentPaths.Joint.Survival
