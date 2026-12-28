import JointForest

namespace FlowShop.CurrentPaths.Joint.Forest
open Real
noncomputable section

variable {c : Config} {P a b m j k : ℕ}

def depthFactor (m : ℕ) := 3*(2*m+1)+20

theorem cap_power (c : Config) (n : ℕ) : cap c n = (1+2*c.β)^n := by
  induction n with
  | zero => rw [cap,pow_zero]
  | succ n ih => rw [cap,ih,pow_succ']

theorem doubling (hb : c.β = 1 / (2:ℝ)^b) :
    2 ≤ (1+2*c.β)^(2^b) := by
  rw [hb]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 < 2 * (1/(2:ℝ)^b) by positivity]) _)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have e : (2:ℝ)^b*(2*(1/2^b)) = 2 := by field_simp
  rw [e]; norm_num

/-- The first infeasible budget is one step past the selected index. -/
theorem budget (big : 2 ≤ (1+2*c.β)^m) (small : c.β ≤ 1/4)
    (ha : 1 ≤ a) (ap : a ≤ P) :
    ∃ j : ℕ, j < 2*m*P ∧
      (4:ℝ)^a/6 < cap c j ∧ cap c j ≤ (4:ℝ)^a/4 ∧
      (∀ i, cap c i ≤ (4:ℝ)^a/4 → i ≤ j) := by
  have hi : (4:ℝ)^a/4 < cap c (2*m*P) := by
    calc
      _ < (4:ℝ)^a := by linarith [show 0 < (4:ℝ)^a by positivity]
      _ ≤ (4:ℝ)^P := pow_le_pow_right₀ (by norm_num) ap
      _ = ((2:ℝ)^2)^P := by norm_num
      _ ≤ (((1+2*c.β)^m)^2)^P := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by norm_num) big _) _
      _ = cap c (2*m*P) := by rw [cap_power,←pow_mul,←pow_mul,←Nat.mul_assoc,Nat.mul_comm m 2]
  have ex : ∃ i, (4:ℝ)^a/4 < cap c i := ⟨_,hi⟩
  have ub := Nat.find_min' ex hi
  have fail := Nat.find_spec ex
  have min := fun i (h : i < Nat.find ex) => le_of_not_gt (Nat.find_min ex h)
  cases z : Nat.find ex with
  | zero =>
    rw [z,cap] at fail
    have e : (4:ℝ)^1 ≤ 4^a := pow_le_pow_right₀ (by norm_num) ha
    norm_num at e
    linarith
  | succ j =>
    rw [z] at ub min fail
    refine ⟨j,ub,?_,min _ (by omega),?_⟩
    · rw [cap] at fail
      nlinarith [mul_le_mul_of_nonneg_right small (positive c j).le]
    · intro i ok
      apply le_of_not_gt
      intro bad
      have cm : 1 ≤ 1+2*c.β := by linarith [c.lo]
      have hm : cap c (j+1) ≤ cap c i := by
        rw [cap_power,cap_power]; exact pow_le_pow_right₀ cm bad
      exact (not_le.mpr fail) (hm.trans ok)

theorem truncation (dlen : j < 2*m*P) (hk : k < P) :
    tail (depthFactor m * P) (j+k) ≤ (1/2:ℝ)^(10*P) := by
  let n := (2*m+1)*P
  have high : j+k ≤ n := by unfold n; rw [Nat.add_mul,one_mul]; omega
  have depth : depthFactor m * P = 3*n + 2*(10*P) := by unfold depthFactor n; ring
  rw [tail,depth,pow_add,pow_mul _ 3 n,pow_mul _ 2 (10*P)]
  calc
    _ ≤ ((2/3:ℝ)^3)^n * ((2/3:ℝ)^2)^(10*P) * 3^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) high) (by positivity)
    _ = ((2/3:ℝ)^3*3)^n * ((2/3:ℝ)^2)^(10*P) := by rw [mul_pow]; ring
    _ ≤ _ := le_trans (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))) (pow_le_pow_left₀
        (by norm_num) (by norm_num) _)

theorem error (dlen : j < 2*m*P) (hk : k < P)
    (large : 240*depthFactor m ≤ P) :
    tail (depthFactor m * P) (j+k) + ((depthFactor m * P:ℕ):ℝ) * (2/(P:ℝ)^50) ≤ 1/60 := by
  have a : (1/2:ℝ)^(10*P) ≤ 1/120 := calc
    _ ≤ (1/2:ℝ)^10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by norm_num
  have b : ((depthFactor m * P:ℕ):ℝ) * (2/(P:ℝ)^50) ≤ 1/120 := by
    have hh : (240*depthFactor m)*P ≤ P^50 := calc
      _ ≤ P*P := Nat.mul_le_mul_right _ large
      _ ≤ P^50 := by rw [←pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)
    have h : (240*(depthFactor m:ℝ))*P ≤ (P:ℝ)^50 := by exact_mod_cast hh
    have p : 0 < P := by omega
    rw [Nat.cast_mul,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [truncation dlen hk]

#print axioms budget
#print axioms error
end
end FlowShop.CurrentPaths.Joint.Forest
