import T2.PathHybrid
namespace FinalT2.Path.Replay
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence FlowShop.CurrentPaths.Joint
open Rounding
noncomputable section
variable {P T k : ℕ} {hp : 2 ≤ P}
set_option exponentiation.threshold 1000

def factor (P : ℕ) (hp : 2 ≤ P) :=
  (1+gamma P hp)^(segments P hp+1)
def rel (P : ℕ) := 1/(2:ℝ)^(99500*(g P+1))

theorem big_factor (hp : 2 ≤ P) : 1 ≤ factor P hp :=
  one_le_pow₀ (le_add_of_nonneg_right (by unfold gamma; positivity))

theorem compare_columns (b : Block) (go : ¬b.v.stop) (M : Matrix P hp)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) (large : 3000 ≤ g P) (k : ℕ) :
    Compares (factor P hp) (eps P) k
      (batch id (pass b A u t) k M)
      (batch (constructed P hp) (pass b A u t) k M) := by
  haveI : NeZero (countRows P) := ⟨by unfold countRows; positivity⟩
  have pos : 0 ≤ eps P := by unfold eps; positivity
  apply hybrid _ _ _ _ _ (big_factor hp) pos
  intro v i
  let p := mean fun x => pass b A u t (Function.update v i x)
  let q := mean fun j => pass b A u t (Function.update v i (constructed P hp j))
  let a := factor P hp
  have ap : 0 ≤ a := zero_le_one.trans (big_factor hp)
  have h : q+eps P ≤ a*(p+eps P)+eps P ∧ 1-p+eps P ≤ a*(1-q+eps P+eps P) :=
    replace_bound b go v i A u t large
  change Compares a (eps P) 1 p q
  simp only [Compares,pow_one,Nat.cast_one,mul_one]
  constructor <;> linarith [mul_nonneg ap pos]

theorem relative_bound {p q a e : ℝ} (h : Compares a e k p q) (big : 1 ≤ a)
    (pos : 0 ≤ e) (p1 : p ≤ 1) :
    q ≤ p+(a^k-1)*min p (1-p)+2*a^k*k*e := by
  have a1 := one_le_pow₀ big (n:=k)
  rcases le_total p (1-p) with hle|hle
  · rw [min_eq_left hle]
    linarith [h.1]
  · rw [min_eq_right hle]
    rcases le_total q p with b|b
    · have x := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr p1)
      have an : 0 ≤ a := zero_le_one.trans big
      exact b.trans ((le_add_of_nonneg_right x).trans (le_add_of_nonneg_right (by positivity)))
    linarith [h.2,mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b)]

theorem inflation {x : ℝ} (nn : 0 ≤ x) (unit : x ≤ 1) (small : 2*k*x ≤ 1) :
    (1+x)^k ≤ 1+2*k*x := by
  have h : 1-k*x ≤ (1-x)^k := by
    have bern := one_add_mul_le_pow (show -2 ≤ -x by linarith) k
    simpa only [sub_eq_add_neg,mul_neg] using bern
  have q : ((1+x)*(1-x))^k ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr unit)) (by nlinarith)
  rw [mul_pow] at q
  have w : (1+x)^k*(1-k*x) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans q
  have v : (1+x)^k ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (1+x)^k)]
  linarith [mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ k*x)]

theorem rate_control (hp : 2 ≤ P) :
    2*(((segments P hp+1)*cols:ℕ):ℝ)*gamma P hp ≤ rel P ∧ rel P ≤ 1 := by
  have h : 2*((segments P hp+1)*cols)*2^(99500*(g P+1)) ≤ R P hp := by
    have p := seg_pos hp
    have c : 4*cols ≤ 2^(250*(g P+1)) :=
      (show 4*cols ≤ 2^56 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    unfold R
    rw [show 99750*(g P+1) = 250*(g P+1)+99500*(g P+1) by omega,pow_add]
    calc
      _ ≤ 2*((2*segments P hp)*cols)*2^(99500*(g P+1)) := by gcongr;omega
      _ = 4*cols*2^(99500*(g P+1))*segments P hp := by ring
      _ ≤ _ := by gcongr
  have rg : 0 < (R P hp:ℝ) := by exact_mod_cast Rpos hp
  unfold gamma rel
  constructor
  · rw [←mul_div_assoc,mul_one,div_le_div_iff₀ rg (by positivity),one_mul]
    exact_mod_cast h
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem factor_control (hp : 2 ≤ P) :
    factor P hp ^ cols ≤ 1+rel P ∧ factor P hp ^ cols ≤ 2 := by
  obtain ⟨a,b⟩ := rate_control hp
  have u : gamma P hp ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (R P hp:ℝ) by exact_mod_cast Rpos hp)).mpr
    rw [one_mul];exact_mod_cast Rpos hp
  have l : factor P hp ^ cols ≤ 1+rel P := by
    unfold factor;rw [←pow_mul]
    exact (inflation (by unfold gamma; positivity) u (a.trans b)).trans (by linarith)
  exact ⟨l,l.trans (by linarith)⟩

theorem additive_control (hp : 2 ≤ P) :
    2*factor P hp^cols*cols*eps P ≤ 1/(P:ℝ)^200 := by
  have e : (4:ℝ)*cols*(P:ℝ)^200 ≤ (P:ℝ)^300 := by
    exact_mod_cast (show 4*cols*P^200 ≤ P^300 from by
      rw [show 300 = 100+200 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 4*cols ≤ 2^100).trans (Nat.pow_le_pow_left hp _)))
  unfold eps
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith [mul_le_mul_of_nonneg_right (factor_control hp).2
    (by positivity : (0:ℝ) ≤ (cols:ℝ)*(P:ℝ)^200)]

theorem all_columns (b : Block) (go : ¬b.v.stop) (M : Matrix P hp)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) (large : 3000 ≤ g P) :
    let p := 1-batch id (pass b A u t) cols M
    let q := 1-batch (constructed P hp) (pass b A u t) cols M
    p - rel P * min p (1-p) - 1/(P:ℝ)^200 ≤ q := by
  let p := batch id (pass b A u t) cols M
  have p₀ : 0 ≤ p := by
    refine (mean_const (A:=Fin cols → Row P hp) 0).symm.le.trans (mean_mono ?_)
    intro x;unfold pass;split <;> norm_num
  have p₁ : p ≤ 1 := by
    refine (mean_mono ?_).trans (mean_const (A:=Fin cols → Row P hp) 1).le
    intro x;unfold pass;split <;> norm_num
  have h := relative_bound (compare_columns b go M A u t large cols) (big_factor hp)
    (by unfold eps; positivity) p₁
  have r := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (factor_control hp).1)
    (le_min p₀ (sub_nonneg.mpr p₁))
  change 1-p-rel P*min (1-p) (1-(1-p))-1/(P:ℝ)^200 ≤
    1-batch (constructed P hp) (pass b A u t) cols M
  rw [sub_sub_cancel,min_comm]
  linarith [additive_control hp]

#print axioms all_columns

end
end FinalT2.Path.Replay

