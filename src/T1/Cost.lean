import T1.Fee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Theorem 1. Count individual arithmetic operations and comparisons.
N = n*m is a dimension parameter, independent of the processing times.
The external vector balancing cost and the counts of rows and columns
are inputs to this calculation. -/
namespace FinalT1.Cost
open Finset Real
noncomputable section

def exponent : ℝ := 1093/250
def gap (ω : ℝ) := (exponent - (ω + 2))/4
def factor (ω : ℝ) := (2/gap ω)^4

theorem gap_pos {ω : ℝ} (h : ω < 593/250) : 0 < gap ω := by
  unfold gap exponent
  linarith

theorem log_bound {x u : ℝ} (hx : 1 ≤ x) (hu : 0 < u) (small : u ≤ 1) :
    log (2*x) ≤ 2/u * x^u := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have a := log_le_sub_one_of_pos (rpow_pos_of_pos hp u)
  rw [log_rpow hp] at a
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have c : 0 < x^u := rpow_pos_of_pos hp _
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',mul_comm (2/u),← mul_div_assoc,le_div_iff₀ hu]
  nlinarith

theorem column {x ω : ℝ} (hx : 1 ≤ x) (hw : ω < 593/250) (lo : 2 < ω) :
    x^(ω+2) * log (2*x)^4 ≤ factor ω * x^exponent := by
  have hp := zero_lt_one.trans_le hx
  have up := gap_pos hw
  have l : 0 ≤ log (2*x) := log_nonneg (by linarith)
  have b := pow_le_pow_left₀ l (log_bound hx up (by unfold gap exponent; linarith)) 4
  refine (mul_le_mul_of_nonneg_left b (rpow_pos_of_pos hp _).le).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast hp.le,mul_left_comm,← rpow_add hp]
  simp only [factor]
  congr 2
  unfold gap
  ring


theorem levels {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : (2:ℝ)^q ≤ 4*x) :
    (q:ℝ) ≤ (2 / log 2) * log (2*x) := by
  have h := log_le_log (by positivity) hq
  have xp := zero_lt_one.trans_le hx
  rw [log_pow,show (4:ℝ)*x = 2*(2*x) by ring,log_mul (by norm_num) (by positivity)] at h
  have c := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2*x by linarith)
  rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith

theorem fee_upper {ω M : ℝ} (hw : 2 < ω) (hM : 0 ≤ M)
    {r c N q : ℕ} (hp : 0 < N) (hr : r ≤ N*q) (hc : c ≤ N) :
    fee ω M r c ≤ M*((N:ℝ)*q*N + (N:ℝ)^(ω+2)*log (2*(N:ℝ))^3) := by
  have vz : 1 ≤ max (1:ℝ) c := le_max_left _ _
  have vp := zero_lt_one.trans_le vz
  have hv : max (1:ℝ) c ≤ N := max_le (by exact_mod_cast hp) (by exact_mod_cast hc)
  have hrr : (r:ℝ) ≤ N*(q:ℝ) := by exact_mod_cast hr
  have pos : 0 ≤ log (2*max (1:ℝ) c) := log_nonneg (by linarith)
  have lg := log_le_log (show 0 < 2*max (1:ℝ) c by positivity)
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  unfold fee
  dsimp only
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hrr hv vp.le (by positivity)) (mul_le_mul
      (rpow_le_rpow vp.le hv (by linarith : 0 ≤ ω + 2))
      (pow_le_pow_left₀ pos lg 3) (by positivity) (by positivity))) hM

def constant (ω M : ℝ) (K : ℕ) :=
  (K:ℝ) + M*(32 + (2/log 2)*factor ω)

/-- Includes rows times columns even in the sparse tall-matrix case.
    This allows the full column count in every round. The factor from
    the rounds and three logarithms from the subroutine are absorbed. -/
theorem total_operations {ω M : ℝ} (lo : 2 < ω) (hi : ω < 593/250)
    (hM : 0 ≤ M) {N q K extra : ℕ} (hp : 0 < N) (hq : 2^q ≤ 4*N)
    (hcube : q^3 ≤ 32*N)
    (rows cols calls : Fin q → ℕ)
    (hr : ∀ i, rows i ≤ N*q) (hc : ∀ i, cols i ≤ N)
    (hs : ∀ i, (calls i:ℝ) ≤ fee ω M (rows i) (cols i))
    (he : extra ≤ K*N^3) :
    ((extra + ∑ j, calls j : ℕ):ℝ) ≤ constant ω M K * (N:ℝ)^exponent := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hp
  have h3 : (N:ℝ)^3 ≤ (N:ℝ)^exponent := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hN (by unfold exponent; norm_num)
  have c : (q:ℝ)^2 ≤ 32*N := by
    have w : q^2 ≤ 32*N := by
      by_cases h : q = 0
      · simp [h]
      exact (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 2 ≤ 3)).trans hcube
    exact_mod_cast w
  have rowTotal : (q:ℝ)*(N*q*N) ≤ 32*(N:ℝ)^exponent := by
    calc
      _ = (q:ℝ)^2 * (N:ℝ)^2 := by ring
      _ ≤ 32*(N:ℝ) * (N:ℝ)^2 := mul_le_mul_of_nonneg_right c (sq_nonneg _)
      _ = 32*(N:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  have lc := levels hN (q:=q) (by exact_mod_cast hq)
  have ln : 0 ≤ log (2*(N:ℝ)) := log_nonneg (by linarith)
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have colTotal : (q:ℝ)*((N:ℝ)^(ω+2)*log (2*(N:ℝ))^3) ≤
      (2/log 2)*factor ω*(N:ℝ)^exponent := by
    calc
      _ ≤ ((2/log 2)*log (2*(N:ℝ)))*((N:ℝ)^(ω+2)*log (2*(N:ℝ))^3) :=
        mul_le_mul_of_nonneg_right lc (by positivity)
      _ = (2/log 2)*((N:ℝ)^(ω+2)*log (2*(N:ℝ))^4) := by ring
      _ ≤ _ := by rw [mul_assoc (2/log 2) (factor ω)]
                  exact mul_le_mul_of_nonneg_left (column hN hi lo) (by positivity)
  have callTotal := sum_le_sum (s:=univ)
    (fun i _ => (hs i).trans (fee_upper lo hM hp (hr i) (hc i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,mul_add] at callTotal
  have pre : (extra:ℝ) ≤ (K:ℝ)*(N:ℝ)^3 := by exact_mod_cast he
  rw [Nat.cast_add,Nat.cast_sum]
  refine (add_le_add (pre.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    (callTotal.trans (mul_le_mul_of_nonneg_left (add_le_add rowTotal colTotal) hM))).trans_eq ?_
  unfold constant
  ring

end
end FinalT1.Cost
