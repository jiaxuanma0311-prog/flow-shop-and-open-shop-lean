import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exponent saving after the quasilinear PCP. All constants are independent of
the input size and of the number of clauses left after preprocessing. -/
noncomputable section
namespace JS.Asympt

def tau (d : ℕ) : ℝ := 1 / (24 * (d:ℝ))
def delta (d c : ℕ) : ℝ := tau d / ((c:ℝ)+1)
def cap (C C' : ℝ) (d c : ℕ) : ℝ :=
  C' * C * (C+1+c) * (1 / delta d c)^(c+1)

variable {M N g C C' : ℝ} {d c : ℕ}

lemma tau_pos (hd : 0 < d) : 0 < tau d := by unfold tau; positivity
lemma delta_pos (hd : 0 < d) (c : ℕ) : 0 < delta d c := by
  unfold delta
  exact div_pos (tau_pos hd) (by positivity)

lemma tau_small (hd : 0 < d) : 2 * tau d ≤ 1 := by
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold tau
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma cap_pos (hd : 0 < d) (hC : 0 < C) (hC' : 0 < C') (c : ℕ) :
    0 < cap C C' d c := by
  have ht := delta_pos hd c
  unfold cap
  positivity

lemma log_power (hd : 0 < d) (hN : 1 ≤ N) (c : ℕ) :
    Real.log N ^ (c+1) ≤ (1 / delta d c)^(c+1) * N ^ tau d := by
  have hN0 : 0 ≤ N := by linarith
  have he : delta d c * ((c+1:ℕ):ℝ) = tau d := by
    rw [delta, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ (N ^ delta d c / delta d c)^(c+1) :=
      pow_le_pow_left₀ (Real.log_nonneg hN) (Real.log_le_rpow_div hN0 (delta_pos hd c)) _
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hN0, he, div_pow, one_pow]
      ring

lemma log_majorant (hC : 1 ≤ C) (hN : 1 ≤ N) (hL : 1 ≤ Real.log N)
    (hM : 1 ≤ M) (hpcp : M ≤ C * N * Real.log N ^ c) :
    Real.log M ≤ (C+1+c) * Real.log N := by
  have hC0 : 0 < C := by linarith
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  apply (Real.log_le_log (by linarith : 0 < M) hpcp).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC0.ne' hN0.ne', Real.log_pow]
  have h1 := Real.log_le_self hC0.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) (Nat.cast_nonneg (α:=ℝ) c)
  linarith [mul_le_mul_of_nonneg_left hL hC0.le]

lemma size_majorant (hd : 0 < d) (hC : 1 ≤ C) (hC' : 0 < C')
    (hN : 1 ≤ N) (hL : 1 ≤ Real.log N) (hM : 1 ≤ M) (hg : 0 < g)
    (hpcp : M ≤ C * N * Real.log N ^ c)
    (hroot : M ^ (1 / (12*(d:ℝ))) ≤ C' * g) :
    M / g ≤ C' * (C * Real.log N ^ c * N ^ (1-2*tau d)) := by
  let t := 2*tau d
  have ht : t = 1 / (12*(d:ℝ)) := by unfold t tau; ring
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr (tau_small hd)
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have hCL : 1 ≤ C * Real.log N ^ c := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hCL0 : 0 ≤ C * Real.log N ^ c := by linarith
  calc
    _ = M ^ (1-t) * (M ^ t / g) := by
      rw [← mul_div_assoc, ← Real.rpow_add hM0, sub_add_cancel, Real.rpow_one]
    _ ≤ M ^ (1-t) * C' := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_iff₀ hg).mpr (ht.symm ▸ hroot)
    _ = C' * M ^ (1-t) := mul_comm _ _
    _ ≤ C' * (C * Real.log N ^ c * N) ^ (1-t) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le (by linarith) ht1) hC'.le
    _ ≤ _ := by
      rw [Real.mul_rpow hCL0 hN0.le]
      apply mul_le_mul_of_nonneg_left _ hC'.le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le hCL (show 1-t ≤ (1:ℝ) by linarith)

/-- Natural logarithms. No lower bound on M in terms of N is required. -/
theorem exponent_bound (hd : 0 < d) (hC : 1 ≤ C) (hC' : 0 < C')
    (hN : 1 ≤ N) (hL : 1 ≤ Real.log N) (hM : 1 ≤ M) (hg : 0 < g)
    (hpcp : M ≤ C * N * Real.log N ^ c)
    (hroot : M ^ (1 / (12*(d:ℝ))) ≤ C' * g) :
    M / g * Real.log M ≤ cap C C' d c * N ^ (1-tau d) := by
  have hN0 : 0 < N := by linarith
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < Real.log N := by linarith
  calc
    _ ≤ C' * (C * Real.log N ^ c * N ^ (1-2*tau d)) * ((C+1+c)*Real.log N) :=
      mul_le_mul (size_majorant hd hC hC' hN hL hM hg hpcp hroot)
        (log_majorant hC hN hL hM hpcp) (Real.log_nonneg hM) (by positivity)
    _ = (C' * C * (C+1+c) * N^(1-2*tau d)) * Real.log N ^ (c+1) := by rw [pow_succ]; ring
    _ ≤ (C' * C * (C+1+c) * N^(1-2*tau d)) * ((1/delta d c)^(c+1) * N^tau d) :=
      mul_le_mul_of_nonneg_left (log_power hd hN c) (by positivity)
    _ = _ := by
      unfold cap
      rw [show 1-tau d = (1-2*tau d)+tau d by ring, Real.rpow_add hN0]
      ring

lemma log_ge_one (hN : 4 ≤ N) : 1 ≤ Real.log N := by
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h2
  have h4 := Real.log_pow (2:ℝ) 2
  norm_num at h4
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 4) hN)
  linarith

def capTwo (C C' : ℝ) (d c : ℕ) : ℝ :=
  cap (max 1 (C / Real.log 2 ^ c)) C' d c / Real.log 2

theorem capTwo_pos (hd : 0 < d) (hC' : 0 < C') (C : ℝ) (c : ℕ) :
    0 < capTwo C C' d c :=
  div_pos (cap_pos hd (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC' c)
    (Real.log_pos (by norm_num))

/-- Base 2 as used in the paper. -/
theorem exponent_bound_two (hd : 0 < d) (hC' : 0 < C')
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hg : 0 < g)
    (hpcp : M ≤ C * N * Real.logb 2 N ^ c)
    (hroot : M ^ (1 / (12*(d:ℝ))) ≤ C' * g) :
    M / g * Real.logb 2 M ≤ capTwo C C' d c * N ^ (1 - 1 / (24*(d:ℝ))) := by
  have hN1 : 1 ≤ N := by linarith
  have hL := log_ge_one hN
  let K := max 1 (C / Real.log 2 ^ c)
  have h : M ≤ K * N * Real.log N ^ c := by
    apply hpcp.trans
    calc
      _ = C / Real.log 2 ^ c * N * Real.log N ^ c := by
        rw [Real.logb, div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        (pow_nonneg (by linarith) _)
  rw [Real.logb, ← mul_div_assoc, capTwo, div_mul_eq_mul_div (cap _ _ _ _)]
  exact div_le_div_of_nonneg_right
    (exponent_bound hd (le_max_left _ _) hC' hN1 hL hM hg h hroot)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))

end JS.Asympt
