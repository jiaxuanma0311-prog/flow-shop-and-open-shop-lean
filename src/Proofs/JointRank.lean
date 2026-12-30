import JointCrossTest
import JointPoint

namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset
noncomputable section

variable {T : ℕ} {Y : Type}

/-- Once a block covers all finite positive slots, only the two
endpoints remain distinct. This also includes the empty clock T = 0. -/
theorem group_large {h : ℕ} (le : T ≤ 2^h) : group (T:=T) h = group T := by
  funext t
  by_cases u : t.val = 0 ∨ t.val = T+1
  · simp only [group,if_pos u]
  have v : t.val - 1 < T := by have := t.isLt; omega
  apply Fin.ext
  simp only [group,if_neg u,Nat.div_eq_of_lt (v.trans_le le),
    Nat.div_eq_of_lt (v.trans Nat.lt_two_pow_self)]

/-- The sentinel at T+1 has a compact rank even when its label is large. -/
def blockRank (h : ℕ) (t : Clock T) : ℕ :=
  if t.val = T+1 then T / 2^h + 2
  else if t.val = 0 then 0 else (t.val-1) / 2^h + 1

theorem rank_bound (h : ℕ) (t : Clock T) : blockRank h t ≤ T / 2^h + 2 := by
  have hd : (t.val-1)/2^h ≤ T/2^h := Nat.div_le_div_right (by have := t.isLt;omega)
  have hz := Nat.zero_le (T/2^h)
  unfold blockRank
  split_ifs <;> omega

theorem rank_order (h : ℕ) {i t : Clock T} (le : i ≤ t) :
    blockRank h i ≤ blockRank h t ∧
      (group h i ≠ group h t → blockRank h i < blockRank h t) := by
  have e : i.val ≤ t.val := le
  have ub : t.val ≤ T+1 := by have := t.isLt;omega
  by_cases same : i.val = t.val
  · have : i = t := Fin.ext same
    subst t
    simp
  by_cases last : t.val = T+1
  · have d : (i.val-1)/2^h ≤ T/2^h := Nat.div_le_div_right (by omega)
    have hz := Nat.zero_le (T/2^h)
    have lt : blockRank h i < blockRank h t := by
      simp only [blockRank,if_pos last,if_neg (show i.val ≠ T+1 by omega)]
      split <;> omega
    exact ⟨lt.le,fun _ => lt⟩
  have a : i.val ≠ T+1 := by omega
  have b : t.val ≠ 0 := by omega
  by_cases first : i.val = 0
  · have lt : blockRank h i < blockRank h t := by
      simp only [blockRank,if_neg a,if_neg last,if_pos first,if_neg b]
      exact Nat.zero_lt_succ _
    exact ⟨lt.le,fun _ => lt⟩
  have d : (i.val-1)/2^h ≤ (t.val-1)/2^h := Nat.div_le_div_right (Nat.sub_le_sub_right e 1)
  have lower : blockRank h i ≤ blockRank h t := by
    simp only [blockRank,if_neg a,if_neg last,if_neg first,if_neg b]
    omega
  refine ⟨lower,fun ne => lt_of_le_of_ne lower ?_⟩
  intro eq
  apply ne
  apply Fin.ext
  simp only [group,if_neg (not_or.mpr ⟨first,a⟩),if_neg (not_or.mpr ⟨b,last⟩)]
  simpa only [blockRank,if_neg a,if_neg last,if_neg first,if_neg b] using eq

theorem rank_scale (h : ℕ) (small : 2^h < T) (t : Clock T) :
    (blockRank h t : ℝ) * (2:ℝ)^h ≤ 3 * (T:ℝ) := by
  have k := Nat.mul_le_mul_right (2^h) (rank_bound h t)
  rw [Nat.add_mul] at k
  have m := Nat.div_mul_le_self T (2^h)
  exact_mod_cast (show blockRank h t * 2^h ≤ 3*T by omega)

theorem capacity_scale (c : Config) (j : ℕ) :
    Forest.cap c j ≤ (2:ℝ)^(exponent c j+1) := by
  have h := (Nat.floor_lt (positive c j).le).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊Forest.cap c j⌋₊)
  push_cast at h
  exact h.le

def rankValue (c : Config) (r j : ℕ) (L : ℝ) (t : Clock T) :=
  Forest.cap c j * L * (blockRank (exponent c j + r) t : ℝ)

theorem rankValue_bound (c : Config) (r j : ℕ) (L : ℝ) (lp : 0 < L)
    (small : 2^(exponent c j + r) < T) (t : Clock T) :
    rankValue c r j L t ≤ 6*T*L/(2:ℝ)^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  let k := blockRank (exponent c j + r) t
  calc
    _ ≤ ((2:ℝ)^(exponent c j+1) * L * k)*2^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (capacity_scale c j) lp.le) (by positivity)) (by positivity)
    _ = 2*L*((k:ℝ) * 2^(exponent c j+r)) := by rw [pow_succ,pow_add];ring
    _ ≤ 2*L*(3*T) := mul_le_mul_of_nonneg_left (rank_scale _ small t) (by positivity)
    _ = _ := by ring

theorem rankValue_mono (c : Config) (r j : ℕ) (L : ℝ) (lp : 0 < L) :
    Monotone (rankValue (T:=T) c r j L) := by
  intro i t le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rank_order _ le).1)
    (mul_pos (positive c j) lp).le

theorem rankValue_detect (c : Config) (r j : ℕ) (L : ℝ) (lp : 0 < L) :
    Detect (rankValue (T:=T) c r j L) (slower c r j) (Forest.cap c j * L) := by
  intro i t le ne
  have h : (blockRank (exponent c j+r) i:ℝ) + 1 ≤ blockRank (exponent c j+r) t := by
    exact_mod_cast Nat.succ_le_of_lt ((rank_order (exponent c j+r) le).2 ne)
  unfold rankValue
  rw [←mul_sub]
  simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (blockRank (exponent c j+r) t:ℝ) -
    blockRank (exponent c j+r) i by linarith) (mul_pos (positive c j) lp).le

def activeLevels (a : Records.Sample Y T) (r : ℕ) :=
  (range (a.j+1)).filter (fun j => 2^(exponent a.cfg j+r) < T)

def clockPotential (a : Records.Sample Y T) (r : ℕ) (L : ℝ) (t : Clock T) :=
  ∑ j ∈ activeLevels a r, rankValue a.cfg r j L t

theorem clock_spec (a : Records.Sample Y T) (r : ℕ) (L : ℝ) (lp : 0 < L) :
    Monotone (clockPotential a r L) ∧
    (∀ t, 0 ≤ clockPotential a r L t) ∧
    (∀ t, clockPotential a r L t ≤ (a.j+1:ℝ)*6*T*L/(2:ℝ)^r) ∧
    ∀ j ≤ a.j, 2^(exponent a.cfg j + r) < T →
      Detect (clockPotential a r L) (slower a.cfg r j) (Forest.cap a.cfg j * L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i t le
    exact sum_le_sum (fun j _ => rankValue_mono _ _ j _ lp le)
  · intro t
    exact sum_nonneg (fun j _ => mul_nonneg (mul_pos (positive a.cfg j) lp).le
      (Nat.cast_nonneg _))
  · intro t
    have cnt : (activeLevels a r).card ≤ a.j+1 :=
      (card_le_card (filter_subset _ (range (a.j+1)))).trans_eq (card_range _)
    have cc : ((activeLevels a r).card:ℝ) ≤ a.j+1 := by exact_mod_cast cnt
    let b := 6*(T:ℝ)*L/(2:ℝ)^r
    calc
      _ ≤ ∑ _j ∈ activeLevels a r, b :=
        sum_le_sum (fun j hj => rankValue_bound a.cfg r j L lp (mem_filter.mp hj).2 t)
      _ = ((activeLevels a r).card:ℝ)*b := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((a.j:ℝ)+1)*b := mul_le_mul_of_nonneg_right cc (by unfold b;positivity)
      _ = _ := by unfold b;ring
  · intro j hj small i t le ne
    have active : j ∈ activeLevels a r :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),small⟩
    unfold clockPotential
    rw [← sum_sub_distrib]
    apply le_trans (rankValue_detect a.cfg r j L lp i t le ne)
    exact single_le_sum (f:=fun k => rankValue a.cfg r k L t - rankValue a.cfg r k L i)
      (fun k _ => sub_nonneg.mpr (rankValue_mono a.cfg r k L lp le)) active

theorem clock_potential (a : Records.Sample Y T) (r : ℕ) (L : ℝ) (lp : 0 < L) :
    ∃ V : Clock T → ℝ, Monotone V ∧ (∀ t, 0 ≤ V t) ∧
      (∀ t, V t ≤ (a.j+1:ℝ)*6*T*L/(2:ℝ)^r) ∧
      ∀ j ≤ a.j, 2^(exponent a.cfg j + r) < T →
        Detect V (slower a.cfg r j) (Forest.cap a.cfg j * L) :=
  ⟨clockPotential a r L,clock_spec a r L lp⟩
end
end FlowShop.CurrentPaths.Joint.Cross
