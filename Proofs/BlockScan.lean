import BatchGreedy
import Mathlib.Tactic.FieldSimp

/-! On a path e, operation i has nominal processing time 2^(e i).
    Level L corresponds to the scale 2^L. -/
namespace FlowShop.Multiscale
open Finset
noncomputable section

def quota (d : ℕ) := 2^d*d^2

def scan (e : ℕ → ℕ) (L : ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0,fun _ => 0)
  | n+1 =>
    let x := scan e L n
    let k := e n
    if k < L ∧ quota (L-k) ≤ x.2 k + 1 then (x.1+1,fun _ => 0)
    else (x.1,fun a => x.2 a + if k = a then 1 else 0)

def block (e : ℕ → ℕ) (L n : ℕ) := (scan e L n).1
def count (e : ℕ → ℕ) (L n b k : ℕ) :=
  ∑ i ∈ range n, if block e L i = b ∧ e i = k then 1 else 0

variable {e : ℕ → ℕ} {k L n : ℕ}

theorem positive {d : ℕ} (hd : 0 < d) : 0 < quota d := by unfold quota; positivity

theorem block_mono (e : ℕ → ℕ) (L : ℕ) : Monotone (block e L) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold block
  rw [scan]
  split <;> simp

theorem below (e : ℕ → ℕ) (hk : k < L) (n : ℕ) :
    (scan e L n).2 k < quota (L-k) := by
  have h := positive (show 0 < L-k by omega)
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [scan]
    split
    · exact h
    · rename_i no
      by_cases eq : e n = k
      · simp only [eq,hk,true_and] at no
        simpa only [eq, if_true] using lt_of_not_ge no
      · simpa only [if_neg eq,Nat.add_zero] using ih

theorem count_step (e : ℕ → ℕ) (L n b k : ℕ) : count e L (n+1) b k =
    count e L n b k + if block e L n = b ∧ e n = k then 1 else 0 :=
  sum_range_succ _ _

theorem later (e : ℕ → ℕ) (L n b k : ℕ) (gt : block e L n < b) :
    count e L n b k = 0 := by
  apply sum_eq_zero
  intro i hi
  have le := block_mono e L (mem_range.mp hi).le
  exact if_neg (fun h => (le.trans_lt gt).ne h.1)

theorem open_count (e : ℕ → ℕ) (L n k : ℕ) :
    count e L n (block e L n) k = (scan e L n).2 k := by
  induction n with
  | zero => simp [count,scan]
  | succ n ih =>
    rw [count_step]
    by_cases hit : e n < L ∧ quota (L-e n) ≤ (scan e L n).2 (e n)+1
    · have inc : block e L (n+1) = block e L n + 1 := by
        unfold block
        rw [scan,if_pos hit]
      rw [inc,later _ _ _ _ _ (by omega),if_neg (by omega),scan,if_pos hit]
    · have stay : block e L (n+1) = block e L n := by
        unfold block
        rw [scan,if_neg hit]
      rw [stay,ih,scan.eq_2 e L n,if_neg hit]
      simp

theorem count_bound (e : ℕ → ℕ) (hk : k < L) (n b : ℕ) :
    count e L n b k ≤ quota (L-k) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_step]
    split
    · rename_i h
      rw [← h.1,open_count]
      exact below e hk n
    · exact ih

def fee (L k : ℕ) : ℚ :=
  if k < L then 2^k / ((L-k:ℕ):ℚ)^2 else 0

theorem fee_nonneg (L k : ℕ) : 0 ≤ fee L k := by unfold fee; split <;> positivity

theorem paid (h : k < L) : quota (L-k) * fee L k = (2:ℚ)^L := by
  have p : 0 < L-k := by omega
  rw [fee,if_pos h,quota,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      mul_assoc,mul_div_cancel₀ _ (by positivity),← pow_add,Nat.sub_add_cancel h.le]

/-- The reserve for the closed blocks has been paid, even if the
    current block is also charged for any one class. -/
theorem reserve_credit (e : ℕ → ℕ) (L n k : ℕ) :
    (block e L n:ℚ)*2^L + ((scan e L n).2 k:ℚ)*fee L k ≤
      ∑ i ∈ range n, fee L (e i) := by
  induction n generalizing k with
  | zero => simp [block,scan]
  | succ n ih =>
    rw [sum_range_succ]
    unfold block at *
    by_cases hit : e n < L ∧ quota (L-e n) ≤ (scan e L n).2 (e n)+1
    · have pay := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hit.2 : (quota (L-e n):ℚ) ≤ (((scan e L n).2 (e n)+1:ℕ):ℚ))
        (fee_nonneg L (e n))
      rw [paid hit.1,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at pay
      rw [scan,if_pos hit]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero]
      linarith only [ih (e n),pay]
    · rw [scan,if_neg hit]
      simp only [Nat.cast_add]
      by_cases eq : e n = k
      · rw [eq,if_pos rfl,Nat.cast_one]
        linarith only [ih k]
      · rw [if_neg eq,Nat.cast_zero,add_zero]
        exact (ih k).trans (le_add_of_nonneg_right (fee_nonneg _ _))

theorem reciprocal (n : ℕ) :
    (∑ d ∈ range n, (1:ℚ) / ((d:ℚ)+1)^2) ≤ 2 - 2 / ((n:ℚ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add ih le_rfl).trans
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℚ) n]

theorem fee_total (k H : ℕ) :
    (∑ j ∈ range H, fee (j+1) k) ≤ 2 * (2:ℚ)^k := by
  have eq (n : ℕ) : (∑ j ∈ range n, fee (j+1) k) =
      (∑ d ∈ range (n-k), (1:ℚ)/((d:ℚ)+1)^2)*2^k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,fee]
      by_cases h : k < n+1
      · rw [if_pos h,show n+1-k = n-k+1 by omega,sum_range_succ,Nat.cast_add,Nat.cast_one]
        ring
      · rw [if_neg h,show n+1-k = n-k by omega,add_zero]
  rw [eq H]
  exact mul_le_mul_of_nonneg_right ((reciprocal _).trans (sub_le_self _ (by positivity)))
    (by positivity)

def duration (e : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, 2^(e i)
def closed (e : ℕ → ℕ) (H n : ℕ) :=
  ∑ j ∈ range H, block e (j+1) n * 2^(j+1)

theorem closed_bound (e : ℕ → ℕ) (H n : ℕ) :
    closed e H n ≤ 2 * duration e n := by
  have h (j : ℕ) : (block e (j+1) n:ℚ)*2^(j+1) ≤
      ∑ i ∈ range n, fee (j+1) (e i) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (fee_nonneg _ _))).trans
      (reserve_credit e (j+1) n 0)
  have a := sum_le_sum (s:=range H) (fun j _ => h j)
  rw [sum_comm (s:=range H) (t:=range n)] at a
  have total := a.trans (sum_le_sum fun i _ => fee_total (e i) H)
  rw [← mul_sum] at total
  unfold closed duration
  exact_mod_cast total

end
end FlowShop.Multiscale
