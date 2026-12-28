import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Theorem 1. Count individual arithmetic operations and comparisons.
N = n*m is a dimension parameter, independent of the processing times.
The external vector balancing cost and the counts of rows and columns
are inputs to this calculation. -/
namespace FlowShop.OperationCount
open Finset Real
noncomputable section

def exponent : ℝ := 1093/250
def gap (ω : ℝ) := (exponent - (ω + 2))/3
def factor (ω : ℝ) := (2/gap ω)^3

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
    x^(ω+2) * log (2*x)^3 ≤ factor ω * x^exponent := by
  have hp := zero_lt_one.trans_le hx
  have up := gap_pos hw
  have l : 0 ≤ log (2*x) := log_nonneg (by linarith)
  have b := pow_le_pow_left₀ l (log_bound hx up (by unfold gap exponent; linarith)) 3
  refine (mul_le_mul_of_nonneg_left b (rpow_pos_of_pos hp _).le).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast hp.le,mul_left_comm,← rpow_add hp]
  simp only [factor]
  congr 2
  unfold gap
  ring

theorem sum_columns {I : Type} [Fintype I] {v : I → ℕ} {ω M : ℝ}
    (hw : 2 < ω) (hh : ω < 593/250)
    (hv : ∀ i, 1 ≤ v i) (tot : ∑ i, (v i : ℝ) ≤ M) (hm : 1 ≤ M) :
    ∑ i, (v i:ℝ)^(ω+2) * log (2*(v i:ℝ))^3 ≤ factor ω * M^exponent := by
  have pos := zero_lt_one.trans_le hm
  have t := gap_pos hh
  have nn : 0 ≤ factor ω := by unfold factor; positivity
  have per (i : I) : (v i:ℝ)^(ω+2) * log (2*(v i:ℝ))^3 ≤
      factor ω * (M^(exponent-1)) * v i := by
    have p : 1 ≤ (v i:ℝ) := by exact_mod_cast hv i
    have up : (v i:ℝ) ≤ M :=
      (single_le_sum (f:=fun k => (v k:ℝ)) (fun k _ => Nat.cast_nonneg _) (mem_univ i)).trans tot
    refine (column p hh hw).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nn
    have ex : 0 ≤ exponent-1 := by unfold exponent; norm_num
    have eq (x : ℝ) (a : 0 < x) : x^(exponent-1) * x = x^exponent := by
      rw [← Real.rpow_add_one a.ne',sub_add_cancel]
    rw [← eq (v i) (zero_lt_one.trans_le p)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _) up ex) (Nat.cast_nonneg _)
  apply (sum_le_sum (s:=univ) (fun i _ => per i)).trans
  rw [← mul_sum]
  have hk := mul_le_mul_of_nonneg_left tot
    (mul_nonneg nn (rpow_pos_of_pos pos (exponent-1)).le)
  rw [mul_assoc _ _ M,← Real.rpow_add_one pos.ne',sub_add_cancel] at hk
  exact hk

/-- N=n*m, U and B are the constants in the row and total column
bounds. A and C are constants for the other steps and vector balancing.
Counts are natural numbers, and an empty list of calls is allowed. -/
theorem total_operations {I : Type} [Fintype I] {n m other : ℕ}
    (u v cost : I → ℕ) {ω U B C A : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hw : 2 < ω) (hh : ω < 593/250)
    (hu : 0 ≤ U) (hb : 1 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (cols : ∀ i, 1 ≤ v i)
    (rows : ∀ i, (u i:ℝ) ≤ U*((n*m:ℕ):ℝ)^2)
    (sumv : ∑ i, (v i:ℝ) ≤ B*((n*m:ℕ):ℝ))
    (calls : ∀ i, (cost i:ℝ) ≤ C*((u i:ℝ)*v i + (v i:ℝ)^(ω+2)*log (2*(v i:ℝ))^3))
    (overhead : (other:ℝ) ≤ A*((n*m:ℕ):ℝ)^3) :
    ((other + ∑ i, cost i : ℕ):ℝ) ≤
      (A + C*(U*B + factor ω * B^exponent)) * ((n*m:ℕ):ℝ)^exponent := by
  let N := ((n*m:ℕ):ℝ)
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos hn hm)
  have pos := zero_lt_one.trans_le hN
  have bp := zero_lt_one.trans_le hb
  have h3 : N^3 ≤ N^exponent := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hN (by unfold exponent; norm_num)
  have sc := sum_columns hw hh cols sumv (one_le_mul_of_one_le_of_one_le hb hN)
  change _ ≤ factor ω * (B*N)^exponent at sc
  rw [Real.mul_rpow bp.le pos.le] at sc
  have ur : (∑ i, (u i:ℝ)*v i) ≤ U*B*N^exponent := by
    refine (sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (rows i) (Nat.cast_nonneg (v i)))).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left sumv (mul_nonneg hu (sq_nonneg N))).trans ?_
    change U*N^2*(B*N) ≤ _
    rw [show U*N^2*(B*N) = U*B*N^3 by ring]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have all := sum_le_sum (s:=univ) (fun i _ => calls i)
  rw [← mul_sum,sum_add_distrib] at all
  rw [Nat.cast_add,Nat.cast_sum]
  have pre := overhead.trans (mul_le_mul_of_nonneg_left h3 ha)
  have post := all.trans (mul_le_mul_of_nonneg_left (add_le_add ur sc) hc)
  refine (add_le_add pre post).trans_eq ?_
  change _ = _ * N^exponent
  ring

end
end FlowShop.OperationCount