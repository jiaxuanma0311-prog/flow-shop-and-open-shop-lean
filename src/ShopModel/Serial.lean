import ShopModel.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

open Finset

namespace ShopModel

variable {ι : Type*} [Fintype ι]

/-- An integer schedule obtained by taking prefix sums in the input order. -/
def serialStart (p rank : ι → ℕ) (i : ι) : ℕ :=
  ∑ a ∈ univ.filter (fun a => rank a < rank i), p a

theorem serial_feasible (p rank : ι → ℕ) (before conflict : ι → ι → Prop)
    (ordered : ∀ i j, before i j → rank i < rank j)
    (distinct : ∀ i j, conflict i j → rank i ≠ rank j) :
    Feasible p before conflict (fun i => (serialStart p rank i : ℝ))
      (∑ i, (p i : ℝ)) := by
  classical
  have cv (s : Finset ι) : ((∑ a ∈ s, p a : ℕ) : ℝ) = ∑ a ∈ s, (p a : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha, Nat.cast_add, ih, sum_insert ha]
  let earlier (i : ι) := univ.filter fun a => rank a < rank i
  have upto (i : ι) :
      (serialStart p rank i : ℝ) + (p i : ℝ) =
        ((∑ a ∈ insert i (earlier i), p a : ℕ) : ℝ) := by
    have hn : i ∉ earlier i := by simp [earlier]
    rw [sum_insert hn, add_comm (p i), Nat.cast_add]
    rfl
  have one (i j : ι) (h : rank i < rank j) :
      (serialStart p rank i : ℝ) + (p i : ℝ) ≤ (serialStart p rank j : ℝ) := by
    rw [upto]
    apply Nat.cast_le.mpr
    apply Finset.sum_le_sum_of_subset
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact h
    · exact lt_trans (mem_filter.mp ha).2 h
  refine ⟨Finset.sum_nonneg (fun a _ => Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro i
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [upto, ← cv univ]
    exact Nat.cast_le.mpr (sum_le_sum_of_subset (subset_univ _))
  · exact fun i j h => one i j (ordered i j h)
  · intro i j h _ _
    exact (lt_or_gt_of_ne (distinct i j h)).imp (one i j) (one j i)

omit [Fintype ι] in
/-- Numbering by job, then by position works regardless of repeated machines. -/
theorem serial_order {job pos : ι → ℕ} {width : ℕ}
    (bound : ∀ i, pos i < width) {i j : ι}
    (h : job i < job j ∨ (job i = job j ∧ pos i < pos j)) :
    job i * width + pos i < job j * width + pos j := by
  rcases h with h | ⟨h,h'⟩
  · have h1 := Nat.mul_le_mul_right width h
    rw [Nat.succ_mul] at h1
    have := bound i
    omega
  · rw [h]
    exact Nat.add_lt_add_left h' _

end ShopModel
