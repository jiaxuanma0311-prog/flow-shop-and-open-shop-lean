import Adaptive
import Mathlib.Tactic.LinearCombination

/-! A.3, Information at a fork. Scalar estimates include atoms on which
one or both laws vanish. The lower comparison uses a Hellinger bound,
which loses a factor of two and suffices for all big-O estimates. -/
namespace FlowShop.CurrentPaths
open Real Finset
open FlowShop.Entropy (h)
noncomputable section

def χ (x y : ℝ) := (x-y)^2 / (x+y)
def test (t x y : ℝ) := 2*t*(x-y) - t^2*(x+y)

theorem χ_nn {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : 0 ≤ χ x y :=
  div_nonneg (sq_nonneg _) (add_nonneg a b)

theorem χ_sup {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (t : ℝ) : test t x y ≤ χ x y := by
  rcases (add_nonneg a b).eq_or_lt with e|e
  · have xx : x = 0 := by linarith
    have yy : y = 0 := by linarith
    simp [test,χ,xx,yy]
  apply (le_div_iff₀ e).mpr
  unfold test
  linarith [sq_nonneg ((x-y)-t*(x+y))]

theorem χ_opt {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    ∃ t, |t| ≤ 1 ∧ χ x y = test t x y := by
  rcases (add_nonneg a b).eq_or_lt with e|e
  · exact ⟨0,by simp,by simp [χ,test,← e]⟩
  refine ⟨(x-y)/(x+y),?_,?_⟩
  · rw [abs_div,abs_of_pos e,div_le_one e]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold χ test
  field_simp
  ring

theorem χ_lipschitz {x y u v : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ u) (d : 0 ≤ v) :
    χ x y ≤ χ u v + 3*(|x-u|+|y-v|) := by
  obtain ⟨t,ht,et⟩ := χ_opt a b
  have l : |2*t-t^2| ≤ 3 := (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    nlinarith [abs_nonneg t])
  have r : |2*t+t^2| ≤ 3 := (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    nlinarith [abs_nonneg t])
  have L : (2*t-t^2)*(x-u) ≤ 3*|x-u| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right l (abs_nonneg _))
  have R : (2*t+t^2)*(v-y) ≤ 3*|y-v| := (le_abs_self _).trans (by
    rw [abs_mul,abs_sub_comm v y]; exact mul_le_mul_of_nonneg_right r (abs_nonneg _))
  have A := χ_sup c d t
  rw [et]
  unfold test at *
  linarith

theorem χ_group {X : Type} (s : Finset X) (p q : X → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x) :
    χ (∑ x ∈ s, p x) (∑ x ∈ s, q x) ≤ ∑ x ∈ s, χ (p x) (q x) := by
  obtain ⟨t,_,et⟩ := χ_opt (sum_nonneg hp) (sum_nonneg hq)
  rw [et]
  refine le_trans ?_ (sum_le_sum fun x hx => χ_sup (hp x hx) (hq x hx) t)
  simp only [test,sum_sub_distrib,sum_add_distrib,← mul_sum,le_refl]

theorem χ_mix {x y z β : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z)
    (lo : 0 ≤ β) (hi : β ≤ 1) :
    χ ((1-β)*x+β*y) z ≤ (1-β)*χ x z+β*χ y z := by
  obtain ⟨t,_,et⟩ := χ_opt (add_nonneg (mul_nonneg (sub_nonneg.mpr hi) a) (mul_nonneg lo b)) c
  rw [et]
  have l := mul_le_mul_of_nonneg_left (χ_sup a c t) (sub_nonneg.mpr hi)
  have r := mul_le_mul_of_nonneg_left (χ_sup b c t) lo
  unfold test at *
  linarith

theorem fork_mean {x y : ℝ} (s : 0 < x+y) :
    fork x y = term x ((x+y)/2)+term y ((x+y)/2) := by
  unfold fork term h
  rw [Real.log_div s.ne' (by norm_num)]
  ring

theorem term_high {x m : ℝ} (a : 0 ≤ x) (b : 0 < m) :
    term x m ≤ x * (x/m - 1) := by
  rcases a.eq_or_lt with e|e
  · simp [← e,term_zero]
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos e b)) a
  rw [Real.log_div e.ne' b.ne'] at h1
  unfold term h
  linarith

theorem fork_high {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    fork x y ≤ χ x y := by
  rcases (add_nonneg a b).eq_or_lt with e|e
  · have xx : x = 0 := by linarith
    have yy : y = 0 := by linarith
    simp [fork,h,χ,xx,yy]
  have m : 0 < (x+y)/2 := by linarith
  rw [fork_mean e]
  refine (add_le_add (term_high a m) (term_high b m)).trans_eq ?_
  unfold χ
  field_simp
  ring

theorem term_low {x m : ℝ} (a : 0 ≤ x) (b : 0 < m) :
    (√x-√m)^2 + x-m ≤ term x m := by
  rcases a.eq_or_lt with e|e
  · simp [← e,term_zero,Real.sq_sqrt b.le]
  have sx := Real.sqrt_pos.mpr e
  have sm := Real.sqrt_pos.mpr b
  have low := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos sm sx)) a
  rw [Real.log_div sm.ne' sx.ne',Real.log_sqrt b.le,Real.log_sqrt e.le,mul_sub x (√m/√x),
    show x * (√m/√x) = √x*√m by
      rw [← mul_div_assoc,div_eq_iff sx.ne']
      linear_combination -(√m) * Real.sq_sqrt a] at low
  unfold term h
  linarith [Real.sq_sqrt a,Real.sq_sqrt b.le]

theorem fork_low {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    χ x y ≤ 4 * fork x y := by
  rcases (add_nonneg a b).eq_or_lt with e|e
  · rw [χ,← e,div_zero]
    exact mul_nonneg (by norm_num) (fork_nn a b)
  have m : 0 < (x+y)/2 := by linarith
  have lo : (√x-√y)^2 ≤ 2 * fork x y := by
    rw [fork_mean e]
    linarith [term_low a m,term_low b m,sq_nonneg (√x+√y-2*√((x+y)/2))]
  have sq : (√x+√y)^2 ≤ 2*(x+y) := by
    linarith [Real.sq_sqrt a,Real.sq_sqrt b,sq_nonneg (√x-√y)]
  have e' : x-y = (√x-√y)*(√x+√y) := by linarith [Real.sq_sqrt a,Real.sq_sqrt b]
  apply (div_le_iff₀ e).mpr
  rw [e',mul_pow]
  linarith [mul_le_mul lo sq (sq_nonneg _) (mul_nonneg (by norm_num) (fork_nn a b))]

end
end FlowShop.CurrentPaths