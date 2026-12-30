import T1.Sparse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace FinalT1.Shop
open Finset
variable (s : Shop)

theorem ordinary_cost (i : s.Op) :
    2^s.ordinary (s.p i.val) * s.B ≤ s.B + 2*(s.p i.val*s.m) := by
  cases eq : s.ordinary (s.p i.val) with
  | zero => simp
  | succ d =>
    have lt : 2^d*s.B < s.p i.val*s.m := lt_of_not_ge fun h => by
      have := (s.ordinary_iff (s.B_pos i)).2 h
      omega
    rw [pow_succ,Nat.mul_right_comm]
    omega

theorem nominal_base (j : ℕ) :
    ∑ i ∈ s.jobs j, (2:ℕ)^s.e false i ≤ 3*s.m := by
  by_cases no : s.jobs j = ∅
  · simp [no]
  obtain ⟨k,_⟩ := nonempty_iff_ne_empty.mpr no
  apply Nat.le_of_mul_le_mul_right _ (s.B_pos k)
  simp only [e, rounded, Bool.false_eq_true, false_and, if_false]
  rw [sum_mul]
  apply le_trans (sum_le_sum fun i _ => s.ordinary_cost i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←sum_mul]
  have hj := Nat.mul_le_mul_right s.B (s.jobs_size j)
  have hk := Nat.mul_le_mul_right s.m (s.job_le j)
  rw [Nat.mul_comm s.B] at hk
  rw [Nat.mul_assoc 3]
  omega

theorem nominal_extra (v : Bool) (j : ℕ) :
    ∑ i ∈ s.jobs j, (2:ℕ)^s.e v i ≤
      (∑ i ∈ s.jobs j, (2:ℕ)^s.e false i) + s.r*2^s.ell := by
  calc
    _ ≤ ∑ i ∈ s.jobs j, ((2:ℕ)^s.e false i + (if s.B < s.p i.val*s.m then 2^s.ell else 0)) := by
      apply sum_le_sum
      intro i _
      simp only [e, rounded, Bool.false_eq_true, false_and, if_false]
      split
      next big =>
        rw [if_pos big.2]
        rcases le_total (s.ordinary (s.p i.val)) s.ell with h|h
        · rw [max_eq_right h]; exact Nat.le_add_left _ _
        · rw [max_eq_left h]; exact Nat.le_add_right _ _
      next => exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (s.long_bound j)) _

theorem nominal (v : Bool) (j : ℕ) :
    ∑ i ∈ s.jobs j, (2:ℕ)^s.e v i ≤ 4*s.m := by
  have a := s.nominal_extra v j
  have b := s.nominal_base j
  have c := s.ell_spec.1
  rw [Nat.mul_comm, Nat.succ_mul] at c
  have : s.r*2^s.ell ≤ s.m := (Nat.le_add_right _ _).trans c
  omega

theorem classes_h : (s.classes true).card ≤ s.h := by
  let times := (range s.n).biUnion fun j => (range s.m).image (s.entry j)
  have sub : s.classes true ⊆ times.image (s.rounded true) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply mem_image_of_mem
    have hi : i ∈ s.jobs (s.job i.val) := by simp [jobs]
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (s.hj i.val),
      mem_image.mpr ⟨_,mem_range.mpr (s.hi i.val),s.entry_at hi⟩⟩
  exact (card_le_card sub).trans card_image_le

theorem raised (i : s.Op) : s.e true i = 0 ∨ s.ell ≤ s.e true i := by
  by_cases h : s.B < s.p i.val*s.m
  · right; simp [e, rounded,h]
  left
  simp only [e,rounded,h,and_false,if_false]
  exact Nat.eq_zero_of_le_zero ((s.ordinary_iff (s.B_pos i)).2 (by simpa using le_of_not_gt h))

theorem range_length :
    Nat.clog 2 s.m ≤ s.ell + 1 + Nat.clog 2 (s.r+2) := by
  apply (Nat.le_pow_iff_clog_le (by decide)).1
  rw [pow_add]
  exact s.ell_spec.2.le.trans (Nat.mul_le_mul_left _
    ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

theorem classes_r : (s.classes true).card ≤ Nat.clog 2 (s.r+2) + 4 := by
  have sub : s.classes true ⊆ insert 0 (Icc s.ell (Nat.clog 2 s.m)) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rcases s.raised i with z|ge
    · exact mem_insert.mpr (.inl z)
    exact mem_insert.mpr (.inr (mem_Icc.mpr ⟨ge,s.e_le true i⟩))
  apply le_trans ((card_le_card sub).trans (card_insert_le _ _))
  rw [Nat.card_Icc]
  have := s.range_length
  omega

theorem clog_log {n k : ℕ} (hn : 2 ≤ n) :
    ((Nat.clog 2 n+k : ℕ):ℝ) ≤ ((k:ℝ)+2) * (Real.log n / Real.log 2) := by
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have u : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have ku := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ t).mpr
  cases e : Nat.clog 2 n with
  | zero =>
    push_cast
    linarith
  | succ d =>
    have low : 2^d < n := lt_of_not_ge fun g => by
      have := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).1 g
      omega
    have q := Real.log_le_log (by positivity : 0 < (2:ℝ)^d)
      (by exact_mod_cast low.le : (2:ℝ)^d ≤ n)
    rw [Real.log_pow] at q
    push_cast
    linarith

theorem classes_m_log (v : Bool) :
    ((s.classes v).card : ℝ) ≤ 3 * (Real.log s.m / Real.log 2) := by
  apply le_trans (Nat.cast_le.mpr (s.classes_m v))
  have b := clog_log (k:=1) s.hm
  norm_num at b ⊢
  exact b

theorem classes_min_log :
    ((s.classes true).card : ℝ) ≤ 6 * min (s.h:ℝ) (Real.log ((s.r:ℝ)+2) / Real.log 2) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  apply le_min
  · exact (Nat.cast_le.mpr s.classes_h).trans (by linarith [Nat.cast_nonneg (α:=ℝ) s.h])
  · apply le_trans (Nat.cast_le.mpr s.classes_r)
    have b := clog_log (n:=s.r+2) (k:=4) (by omega)
    norm_num at b ⊢
    exact b
end FinalT1.Shop

