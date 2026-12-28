import WholeColors

/-! Prefix sums for integral start times on a single machine or along
    the common list of batches. No positivity condition on slot lengths. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {I : Type} [DecidableEq I]

def front (b : Finset I) (r w : I → ℕ) (x : I) :=
  ∑ y ∈ b.filter (fun y => r y < r x), w y

theorem front_total {b : Finset I} {x : I} (h : x ∈ b) (r w : I → ℕ) :
    front b r w x + w x ≤ ∑ i ∈ b, w i := by
  have n : x ∉ b.filter (fun y => r y < r x) := by simp
  rw [add_comm,front,← sum_insert n]
  exact sum_le_sum_of_subset (insert_subset h (filter_subset _ _))

theorem front_lt {b : Finset I} {x y : I} (h : x ∈ b) {r : I → ℕ} (w : I → ℕ)
    (lt : r x < r y) : front b r w x + w x ≤ front b r w y := by
  have n : x ∉ b.filter (fun z => r z < r x) := by simp
  rw [add_comm,front,← sum_insert n]
  apply sum_le_sum_of_subset
  exact insert_subset (mem_filter.mpr ⟨h,lt⟩) (by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,l.trans lt⟩)

theorem front_ne {b : Finset I} {x y : I} (h : x ∈ b) (g : y ∈ b)
    {r : I → ℕ} (w : I → ℕ) (ne : r x ≠ r y) :
    front b r w x + w x ≤ front b r w y ∨
    front b r w y + w y ≤ front b r w x :=
  (lt_or_gt_of_ne ne).imp (front_lt h w) (front_lt g w)


end
end FlowShop.Whole

