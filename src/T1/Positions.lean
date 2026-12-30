import T1.Windows

namespace FinalT1
open Finset
noncomputable section

def Moving (x : ℕ → ℕ) (m : ℕ → Bool) (q : ℕ) :=
  ∀ j < q, x j = x (j+1) + if m j then 2^j else 0

theorem drift {x m q} (mx : Moving x m q) (j : ℕ) (hj : j ≤ q) :
    x j ≤ x 0 ∧ x 0 < x j + 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have t := mx j hj
    rw [pow_succ]
    split at t <;> omega

def label (x : ℕ → ℕ) (a : ℕ) := (x a / 2^a)*2^a

theorem frozen {x m q} (mx : Moving x m q) (a : ℕ) (ha : a ≤ q) :
    label x a ≤ x 0 ∧ x 0 < label x a + 2*2^a := by
  obtain ⟨h1,h2⟩ := drift mx a ha
  have lo := Nat.div_mul_le_self (x a) (2^a)
  have hi := Nat.mod_lt (x a) (by positivity : 0 < 2^a)
  have val := Nat.div_add_mod (x a) (2^a)
  unfold label
  rw [Nat.mul_comm (_ / _)]
  omega

def reserve (gap : ℕ → Bool) (q : ℕ) : ℕ :=
  ∑ j ∈ range q, if gap j then 2^j else 0

theorem keep_reserve {x y m n q} (mx : Moving x m q) (my : Moving y n q)
    (gap : ℕ → Bool) (g : ∀ j < q, m j ≠ n j → gap j = true)
    (i : ℕ) (hi : i ≤ q) :
    x 0 + y i ≤ y 0 + x i + reserve gap i := by
  induction i with
  | zero => simp [reserve,add_comm]
  | succ i ih =>
    have a := mx i hi
    have b := my i hi
    have h := ih (by omega)
    have t := g i hi
    unfold reserve at *
    rw [sum_range_succ]
    have power : (0:ℕ) ≤ 2^i := Nat.zero_le _
    cases em : m i <;> cases en : n i <;> cases eg : gap i <;>
      simp only [em,en,eg,if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] at * <;>
      first | omega | exact False.elim (t (by decide))

theorem increasing_labels {x y m n q} (mx : Moving x m q) (my : Moving y n q)
    (gap : ℕ → Bool) (g : ∀ j < q, m j ≠ n j → gap j = true)
    {a b : ℕ} (ha : a < q) (hb : b < q)
    (start : x q + 2*2^b + reserve gap q ≤ y q) : label x a < label y b := by
  have v := keep_reserve mx my gap g q le_rfl
  have l := frozen mx a (by omega)
  have r := frozen my b (by omega)
  omega

def chargeWeight (d : ℕ) : ℝ := ((d:ℝ)+1)*((3/5:ℝ)^d)^2

theorem weight_cap (d : ℕ) : chargeWeight d ≤ 1 := by
  induction d with
  | zero => norm_num [chargeWeight]
  | succ d ih =>
    unfold chargeWeight at *
    rw [pow_succ (3/5:ℝ) d]
    push_cast
    have h : 0 ≤ (d:ℝ)*((3/5:ℝ)^d)^2 := by positivity
    nlinarith [sq_nonneg ((3/5:ℝ)^d)]

def atScale (a j : ℕ) : ℝ :=
  if a ≤ j then chargeWeight (j-a) else 0

def gapTail (t : ℕ) : ℝ :=
  (625/49+(25/7)*(t:ℝ))*(18/25:ℝ)^t

theorem gap_recur (t : ℕ) :
    gapTail t = 2^t * chargeWeight t + gapTail (t+1) := by
  unfold gapTail chargeWeight
  rw [pow_succ (18/25:ℝ) t]
  push_cast
  have e : (18/25:ℝ)^t = 2^t*((3/5:ℝ)^t)^2 := by
    rw [← pow_mul, mul_comm t 2, pow_mul, ← mul_pow]
    norm_num
  rw [e]
  ring

theorem totalWeight (a q : ℕ) :
    (∑ j ∈ range q, (2:ℝ)^j * atScale a j) +
      2^a * gapTail (q-a) = (625/49:ℝ)*2^a := by
  induction q with
  | zero => simp [gapTail,mul_comm]
  | succ q ih =>
    rw [sum_range_succ]
    by_cases h : a ≤ q
    · rw [atScale, if_pos h, Nat.succ_sub h]
      have p : (2:ℝ)^q = 2^a * 2^(q-a) := by
        rw [← pow_add, Nat.add_sub_of_le h]
      rw [p, ← ih, gap_recur (q-a)]
      ring
    · rw [atScale, if_neg h,show q+1-a = q-a by omega]
      simpa only [mul_zero,add_zero] using ih

theorem weighted_cap (a q : ℕ) :
    (∑ j ∈ range q, (2:ℝ)^j * atScale a j) ≤ 13*2^a := by
  have t := totalWeight a q
  have p : 0 ≤ (2:ℝ)^a * gapTail (q-a) := by unfold gapTail; positivity
  linarith [show (0:ℝ) ≤ 2^a by positivity]

end
end FinalT1
