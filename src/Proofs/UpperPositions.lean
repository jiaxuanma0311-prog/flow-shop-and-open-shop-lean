import UpperWindows

namespace CurrentUpper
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

def consecutive : List ℝ → Prop
 | [] => True
 | [w] => 0 ≤ w
 | w :: v :: ws => 0 ≤ w ∧ 1 ≤ w+v ∧ consecutive (v :: ws)

theorem gapPairs (ws : List ℝ) (ok : consecutive ws) :
    ((ws.length - 1 : ℕ) : ℝ) ≤ 2*ws.sum := by
  have aux (x : ℝ) (xs : List ℝ) (good : consecutive (x::xs)) :
      0 ≤ x ∧ (xs.length:ℝ) ≤ 2*(x::xs).sum-x := by
    induction xs generalizing x with
    | nil =>
      change 0 ≤ x at good
      simp only [List.length_nil, Nat.cast_zero, List.sum_cons, List.sum_nil]
      exact ⟨good,by linarith⟩
    | cons y ys ih =>
      obtain ⟨a,b,c⟩ := good
      obtain ⟨_,tail⟩ := ih y c
      refine ⟨a,?_⟩
      rw [List.length_cons,List.sum_cons]
      push_cast
      linarith
  cases ws with
  | nil => simp
  | cons x xs =>
    obtain ⟨lo,high⟩ := aux x xs ok
    rw [List.length_cons,Nat.add_sub_cancel]
    linarith

/-- Apply the consecutive-block estimate for every scale. -/
theorem total_reserve {ι : Type} [Fintype ι] (a : ι → ℕ)
    (ws : ℕ → List ℝ) (q : ℕ)
    (adj : ∀ j < q, consecutive (ws j))
    (all : ∀ j < q, (ws j).sum = ∑ i, atScale (a i) j) :
    (∑ j ∈ range q, (2:ℝ)^j * (((ws j).length - 1 : ℕ):ℝ)) ≤
      26 * ∑ i, (2:ℝ)^(a i) := by
  have s : (∑ j ∈ range q, (2:ℝ)^j * (((ws j).length - 1 : ℕ):ℝ)) ≤
      ∑ j ∈ range q, ∑ i, 2*((2:ℝ)^j * atScale (a i) j) := by
    apply sum_le_sum
    intro j hj
    have l := mem_range.mp hj
    have b := gapPairs (ws j) (adj j l)
    rw [all j l] at b
    rw [←mul_sum,←mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  rw [sum_comm (s:=range q)] at s
  rw [mul_sum]
  refine s.trans (sum_le_sum ?_)
  intro i _
  rw [←mul_sum]
  linarith [weighted_cap (a i) q]

theorem bounded_label {x m q} (mx : Moving x m q) {a : ℕ} (ha : a < q)
    {k : ℕ} (cap : x q ≤ 168*k) (size : 2^q ≤ 4*k) :
    label x a < 172*k := by
  obtain ⟨lo,_⟩ := frozen mx a (by omega)
  obtain ⟨_,hi⟩ := drift mx q le_rfl
  omega


/-- The rounded job length bound for both sections is at most six units of k.
    The initial position is twice a prefix sum, plus preceding reservations. -/
theorem label_from_partition {ι : Type} [Fintype ι]
    (a : ι → ℕ) (ws : ℕ → List ℝ) (q k : ℕ)
    (adj : ∀ j < q, consecutive (ws j))
    (all : ∀ j < q, (ws j).sum = ∑ i, atScale (a i) j)
    (nominal : (∑ i, (2:ℝ)^(a i)) ≤ 6*(k:ℝ))
    {x m} (mx : Moving x m q) {e : ℕ} (he : e < q)
    (initial : (x q:ℝ) ≤ 2*(∑ i, (2:ℝ)^(a i)) +
       ∑ j ∈ range q, (2:ℝ)^j * (((ws j).length - 1 : ℕ):ℝ))
    (size : 2^q ≤ 4*k) :
    label x e < 172*k := by
  have r := total_reserve a ws q adj all
  have cap : (x q:ℝ) ≤ 168*(k:ℝ) := by linarith
  exact bounded_label mx he (by exact_mod_cast cap) size

theorem label_count {k p : ℕ} (zs : Finset ℕ) (hp : 0 < p) (small : p ≤ 2*k)
    (keys : ∀ z ∈ zs, z*p < 172*k) :
    zs.card * p ≤ 174*k := by
  have sub : zs ⊆ range (172*k/p+1) := by
    intro z hz
    have h : z ≤ 172*k/p :=
      (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_lt (keys z hz))
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have s := card_le_card sub
  rw [card_range] at s
  have m := Nat.mul_le_mul_right p s
  rw [Nat.succ_mul] at m
  have b := Nat.div_mul_le_self (172*k) p
  omega

end
end CurrentUpper
