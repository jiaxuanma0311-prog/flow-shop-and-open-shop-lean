import UpperMidpoint
namespace CurrentUpper.Greedy
open Finset FlowShop FlowShop.Compression
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {s : Shop} {k : ℕ}
variable (d : Cuts s k I)

def value (j a l : ℕ) :=
  ∑ i, if (d.item i).job = a ∧ (d.item i).lo = l then Midpoint.w d j i else 0

omit [Fintype I] in
theorem left_valid (i : I) : (d.item i).lo < s.m := by
  obtain ⟨l,hl⟩ := d.some i
  exact ((d.cover i l).mpr hl).1.trans_lt (d.valid i l hl).1

theorem value_bounds (j a l : ℕ) : 0 ≤ value d j a l ∧ value d j a l ≤ 1 := by
  by_cases e : ∃ i, (d.item i).job = a ∧ (d.item i).lo = l
  · obtain ⟨i,x,y⟩ := e
    unfold value
    rw [sum_eq_single i, if_pos ⟨x,y⟩]
    · exact Midpoint.bounds d j i
    · intro t _ ne
      exact if_neg (fun h => ne (Midpoint.unique d (h.1.trans x.symm) (h.2.trans y.symm)))
    · simp
  · push_neg at e
    have none : ∀ i, ¬((d.item i).job = a ∧ (d.item i).lo = l) := fun i h => e i h.1 h.2
    simp [value,none]

/-- Disintegrate one job by left endpoint, including zero weights at
    all unused starts. An unused start never opens a new block. -/
theorem collect (j a : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    (∑ l ∈ range s.m, if keep l then value d j a l else 0) =
    ∑ i, if (d.item i).job = a ∧ keep (d.item i).lo then Midpoint.w d j i else 0 := by
  let h (i : I) (l : ℕ) :=
    if keep l then (if (d.item i).job = a ∧ (d.item i).lo = l then Midpoint.w d j i else 0)
    else 0
  have point (l : ℕ) : (if keep l then value d j a l else 0) = ∑ i, h i l := by
    by_cases e : keep l <;> simp [value,h,e]
  simp_rw [point]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (d.item i).lo]
  · by_cases u : keep (d.item i).lo <;> simp [h,u]
  · intro b _ neq
    simp [h, Ne.symm neq]
  · exact fun out => False.elim (out (mem_range.mpr (left_valid d i)))

theorem value_sum (j a : ℕ) :
    (∑ l ∈ range s.m, value d j a l) =
    ∑ i ∈ univ.filter (fun t => (d.item t).job = a), Midpoint.w d j i := by
  simpa only [ite_true,and_true,sum_filter] using collect d j a (fun _ => True)

end
end CurrentUpper.Greedy
