import T1.Sparse
import T1.CostSearch
namespace FinalT1.Cost
open Finset
variable (s : Shop)

theorem sparseB : s.B = max
    (univ.sup fun i : s.Op => ∑ t ∈ s.jobs (s.job i.val), s.p t.val)
    (univ.sup fun i : s.Op => ∑ t ∈ s.machines (s.mac i.val), s.p t.val) := by
  apply le_antisymm
  · unfold Shop.B
    apply max_le_max
    · apply Finset.sup_le
      intro j _
      by_cases h : (s.jobs j).Nonempty
      · obtain ⟨i,hi⟩ := h
        have he := (mem_filter.mp hi).2
        rw [← he]
        exact le_sup (f := fun k : s.Op => ∑ t ∈ s.jobs (s.job k.val), s.p t.val) (mem_univ i)
      · simp [not_nonempty_iff_eq_empty.mp h]
    · apply Finset.sup_le
      intro a _
      by_cases h : (s.machines a).Nonempty
      · obtain ⟨i,hi⟩ := h
        have he := (mem_filter.mp hi).2
        rw [← he]
        exact le_sup (f := fun k : s.Op => ∑ t ∈ s.machines (s.mac k.val), s.p t.val) (mem_univ i)
      · simp [not_nonempty_iff_eq_empty.mp h]
  · exact max_le (Finset.sup_le (fun i _ => s.job_le _))
      (Finset.sup_le (fun i _ => s.mac_le _))

def longCount (j : ℕ) := ((s.jobs j).filter (fun t => s.least j < s.p t.val)).card

theorem sparseR : s.r = univ.sup fun i : s.Op => longCount s (s.job i.val) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    rw [s.longs_card]
    by_cases h : (s.jobs j).Nonempty
    · obtain ⟨i,hi⟩ := h
      rw [← (mem_filter.mp hi).2]
      exact le_sup (f := fun k : s.Op => longCount s (s.job k.val)) (mem_univ i)
    · simp [not_nonempty_iff_eq_empty.mp h]
  · apply Finset.sup_le
    intro i _
    unfold longCount
    rw [← s.longs_card]
    exact le_sup (f := fun j => (s.longs j).card) (mem_range.mpr (s.hj i.val))

theorem ell_search :
    scan (fun j => decide (2^(j+1)*(s.r+1) ≤ s.m)) s.q = (s.ell,s.q) := by
  have h (j) (_ : j < s.q) : decide (2^(j+1)*(s.r+1) ≤ s.m) = true ↔ j < s.ell := by
    rw [decide_eq_true_eq]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_contra! f
      have le := Nat.mul_le_mul_right (s.r+1) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ f))
      exact (not_lt_of_ge (le.trans k)) s.ell_spec.2
    · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) k)).trans s.ell_spec.1
  rw [scan_count h,min_eq_right (by have := s.ell_le; unfold Shop.q; omega)]

theorem ordinary_search (i : s.Op) :
    scan (fun j => decide (2^j*s.B < s.p i.val*s.m)) s.q = (s.ordinary (s.p i.val),s.q) := by
  have h (j) (_ : j < s.q) : decide (2^j*s.B < s.p i.val*s.m) = true ↔
      j < s.ordinary (s.p i.val) := by
    rw [decide_eq_true_eq,←not_le,←s.ordinary_iff (s.B_pos i),not_le]
  rw [scan_count h,min_eq_right (by have := s.ordinary_le i; unfold Shop.q; omega)]

/-- The size parameter counts the binary dimension fields, the listed
processing-time fields and one unit per record. Machine/job IDs can only
increase the explicit input size. -/
def pBits := ∑ i, (Nat.log 2 (s.p i)+1)
def input := 2 + s.N + Nat.log 2 s.m + Nat.log 2 s.n + pBits s

theorem input_pos : 1 ≤ input s := by unfold input; omega
theorem input_N : s.N+1 ≤ input s := by unfold input; omega
theorem input_q : s.q ≤ input s := by
  have h := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.m).le
  unfold Shop.q input
  omega

theorem input_p (i : Fin s.N) : s.p i ≤ 2^pBits s := by
  have h : Nat.log 2 (s.p i)+1 ≤ pBits s :=
    single_le_sum (f := fun k => Nat.log 2 (s.p k)+1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (Nat.pow_le_pow_right (by decide) h)

theorem input_B : s.B ≤ 2^(input s) := by
  have g (a : Finset s.Op) : (∑ i ∈ a, s.p i.val) ≤ 2^(input s) := by
    have b := sum_le_sum (s:=a) (fun i _ => input_p s i.val)
    rw [sum_const,smul_eq_mul] at b
    have c : a.card ≤ 2^s.N :=
      (card_le_univ _).trans (s.ops_le.trans (Nat.lt_two_pow_self).le)
    apply (b.trans (Nat.mul_le_mul_right _ c)).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold input
    omega
  exact max_le (Finset.sup_le (fun _ _ => g _)) (Finset.sup_le (fun _ _ => g _))

theorem input_logB : Nat.log 2 s.B ≤ input s := by
  have h := Nat.log_mono_right (b:=2) (input_B s)
  rwa [Nat.log_pow (by decide)] at h

end FinalT1.Cost
