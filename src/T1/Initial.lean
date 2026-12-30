import T1.Prefix
import T1.Round
namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (e : s.Op → ℕ)

theorem k_le (j : ℕ) (i : s.Op) :
    (s.k e j i:ℝ) ≤ ∑ t ∈ s.jobs (s.job i.val), s.w e j t := by
  apply (Nat.floor_le (add_nonneg (s.pre_pos e j i) (s.w_bound e j i).1)).trans
  rw [← s.upto]
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => (s.w_bound e j t).1)
  intro t ht
  rcases mem_insert.mp ht with rfl|mem
  · simp [jobs]
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp mem).2.1⟩

theorem initial_le (cost : ∀ j, (∑ t ∈ s.jobs j, (2:ℕ)^e t) ≤ 4*s.m)
    (i : s.Op) : s.initial e i ≤ 156*s.m := by
  let J := s.jobs (s.job i.val)
  have vol : (∑ t ∈ J, (2:ℝ)^e t) ≤ 4*s.m := by exact_mod_cast cost (s.job i.val)
  have g : ((s.initial e i):ℝ) ≤ 156*s.m := by
    unfold initial
    push_cast
    calc
      _ ≤ ∑ j ∈ range s.q, 3 * (2:ℝ)^j * ∑ t ∈ J, s.w e j t := by
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (s.k_le e j i) (by positivity)
      _ = ∑ t ∈ J, 3 * ∑ j ∈ range s.q, (2:ℝ)^j * s.w e j t := by
        simp_rw [mul_sum, mul_assoc]
        rw [sum_comm]
      _ ≤ ∑ t ∈ J, 3 * (13*(2:ℝ)^e t) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (weighted_cap _ _) (by norm_num)
      _ ≤ _ := by simp_rw [← mul_sum]; linarith
  exact_mod_cast g

def changed (i t : s.Op) (j : ℕ) := decide (s.block e j i ≠ s.block e j t)

theorem space {i t : s.Op} (same : s.job i.val = s.job t.val) (lt : i.val < t.val)
    (ht : e t < s.q) :
    s.initial e i + 2 * 2^e t + reserve (s.changed e i t) s.q ≤ s.initial e t := by
  have unit : 2 * 2^e t = ∑ j ∈ range s.q, if j = e t then 2 * 2^j else 0 := by simp [ht]
  unfold initial reserve
  rw [unit, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h := s.ordered e j same lt
  rcases h.eq_or_lt with eq | up
  · have no : j ≠ e t := by
      rintro rfl
      exact (s.rises e same lt).ne eq
    have b : s.block e j i = s.block e j t := Prod.ext same eq
    simp [changed,no,b,eq]
  · have h' := Nat.mul_le_mul_left (3*2^j) (Nat.succ_le_of_lt up)
    rw [Nat.mul_succ] at h'
    split_ifs <;> omega

theorem top : 2^Nat.clog 2 s.m ≤ 2*s.m := by
  cases e' : Nat.clog 2 s.m with
  | zero => have := s.hm; simp; omega
  | succ d =>
    have low : 2^d < s.m := lt_of_not_ge fun t => by
      have g := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp t
      omega
    rw [pow_succ]
    omega

theorem two_q : 2^s.q ≤ 4*s.m := by
  rw [q,pow_add,pow_one]
  have := s.top
  omega

theorem lt_q (v : Bool) (i : s.Op) : s.e v i < s.q := by
  have := s.e_le v i
  unfold q
  omega

end
end FinalT1.Shop
