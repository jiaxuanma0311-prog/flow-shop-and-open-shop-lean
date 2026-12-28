import SeedExistParameters

namespace FlowShop.CurrentPaths.Joint.Family
open Forest
noncomputable section

/-- An elementary growth bound for the expected output count. -/
theorem inflation {x : ℝ} {d : ℕ} (nn : 0 ≤ x) (unit : x ≤ 1)
    (limit : (d:ℝ)*x ≤ 1/6) : (1+x)^d ≤ 6/5 := by
  have h : (5:ℝ)/6 ≤ (1-x)^d := by
    have bern := one_add_mul_le_pow (show -2 ≤ -x by linarith) d
    rw [sub_eq_add_neg]
    linarith
  have q : ((1+x)*(1-x))^d ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr unit)) (by nlinarith)
  rw [mul_pow] at q
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+x)^d)]

theorem polynomial_loss {W P d : ℕ} (hp : 2 ≤ P) (width : W < 2*P)
    (depth : d ≤ P^2) :
    (1+(W:ℝ)*(1/(P:ℝ)^110))^d ≤ 6/5 := by
  have pos : 0 < P := by omega
  have h : 12 ≤ P^107 := by
    exact le_trans (by decide : 12 ≤ 2^4)
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right pos (by decide : 4 ≤ 107)))
  have f : 6*(d*W) ≤ P^110 := calc
    _ ≤ 6*(P^2*(2*P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul depth width.le)
    _ = 12*P^3 := by ring
    _ ≤ P^107 * P^3 := Nat.mul_le_mul_right _ h
    _ = P^110 := by rw [←pow_add]
  have hW : W ≤ P^110 := calc
    _ ≤ 2*P := width.le
    _ ≤ P*P := Nat.mul_le_mul_right _ hp
    _ ≤ P^110 := by rw [←pow_two]; exact Nat.pow_le_pow_right pos (by decide)
  apply inflation (by positivity)
  · rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast hW
  · rw [←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),
      one_mul,mul_comm]
    exact_mod_cast f

/-- Convert the multiplicative length estimate to the exact shortness
    condition in ProofData for the unadjusted strings. -/
theorem short_from_growth {W P J L : ℕ} {I U : Type}
    [Fintype U] [Nonempty U] (g : Generator J L P I U)
    (hp : 2 ≤ P) (width : W < 2*P) (depth : g.d ≤ P^2)
    (budget : cap g.c g.j ≤ (L:ℝ)/4)
    (growth : ∀ k, (draw U).E (fun u => ((g.raw k u).length:ℝ)) ≤
         cap g.c g.j * (1+(W:ℝ)*(1/(P:ℝ)^110))^g.d) :
    ∀ k, (draw U).E (fun u => ((g.raw k u).length:ℝ)) ≤ L*(3/10:ℝ) := by
  intro k
  refine (growth k).trans ?_
  have bound := mul_le_mul budget (polynomial_loss hp width depth) (by positivity) (by positivity)
  linarith

theorem depth_square {b P : ℕ} (large : 240*depthFactor (2^b) ≤ P) : D b P ≤ P^2 := by
  rw [D,pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms short_from_growth
end
end FlowShop.CurrentPaths.Joint.Family
