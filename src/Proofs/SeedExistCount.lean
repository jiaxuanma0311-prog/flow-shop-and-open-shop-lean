import SeedExistProgram

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A R : Type} [Fintype A] [Fintype R] {P b W : ℕ}

set_option exponentiation.threshold 1100 in
theorem rough_count {a : ℕ} (p : 2 ≤ P) (aw : a ≤ P^b) (ww : W < 2*P) :
    4 * (500*P + 2*P^500 + (a*P^500*W)*(500*P)) ≤ P^(b+780) := by
  have pos : 0 < P := by omega
  have h : P ≤ P^(b+502) := Nat.le_self_pow (by omega) _
  have g : P^500 ≤ P^(b+502) := Nat.pow_le_pow_right pos (by omega)
  have term : (a*P^500*W)*(500*P) ≤ 1000*P^(b+502) := calc
    _ ≤ (P^b*P^500*(2*P))*(500*P) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ aw) ww.le)
    _ = 1000*P^(b+502) := by rw [pow_add]; ring
  have extra : 6008 ≤ P^278 := calc
    _ ≤ 2^13 := by decide
    _ ≤ P^13 := Nat.pow_le_pow_left p _
    _ ≤ P^278 := Nat.pow_le_pow_right pos (by decide)
  rw [show b+780 = 278 + (b+502) by omega,pow_add]
  exact le_trans (by omega) (Nat.mul_le_mul_right _ extra)

theorem exp_bound (a P W : ℕ) :
    (P:ℝ)^500 * (2^(P^500) * ((P:ℝ)^500)^(a*P^500*W)) ≤
      exp ((500*P + 2*P^500 + (a*P^500*W)*(500*P) : ℕ) : ℝ) := by
  have hp : (P:ℝ) ≤ exp P :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h2 : (2:ℝ) ≤ exp 2 :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h : (P:ℝ)^500 ≤ exp ((500*P : ℕ) : ℝ) := by
    rw [Nat.cast_mul,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hp _
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul (a*P^500*W),Nat.cast_mul 2 (P^500),
    exp_add,exp_add,mul_assoc (exp _),mul_comm ((2 : ℕ) : ℝ),exp_nat_mul,exp_nat_mul,Nat.cast_ofNat]
  exact mul_le_mul h (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _)
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem capacity (p : 2 ≤ P) (aw : Fintype.card A ≤ P^b) (ww : W < 2*P)
    (rows : P^(b+1000) ≤ Fintype.card R) :
    (Fintype.card (Description A W (P^500)) : ℝ) ≤
       exp (Fintype.card R * (1/(P:ℝ)^110)^2 / 4) := by
  rw [descriptions,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (exp_bound _ _ _) (exp_le_exp.mpr ?_)
  have pos : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  let C := 500*P + 2*P^500 + (Fintype.card A*P^500*W)*(500*P)
  have c : 4*C ≤ P^(b+780) := rough_count p aw ww
  have d : (4*C)*P^220 ≤ Fintype.card R := by
    refine le_trans (Nat.mul_le_mul_right _ c) ?_
    rw [← pow_add,show b+780+220 = b+1000 by omega]
    exact rows
  have e : (4*(C:ℝ))*(P:ℝ)^220 ≤ (Fintype.card R:ℝ) := by exact_mod_cast d
  change (C:ℝ) ≤ _
  rw [div_pow,one_pow,←pow_mul,show 110*2=220 by rfl,←mul_div_assoc,mul_one,
    le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity),mul_comm (C:ℝ)]
  exact e

#print axioms capacity

end Existence
end
end FlowShop.CurrentPaths.Seed
