import ShopModel.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace ShopModel.Feasible

variable {ι : Type*} {p : ι → ℕ} {before conflict : ι → ι → Prop}
    {start : ι → ℝ} {C : ℝ}

/-- Pairwise exclusion can come from a shared resource or a prescribed route.
Zero-duration visits need not be separated from any other visit. -/
theorem load_le_of_conflict_or_order
    (h : Feasible p before conflict start C) (s : Finset ι)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → conflict i j ∨ before i j ∨ before j i) :
    ∑ i ∈ s, (p i : ℝ) ≤ C := by
  classical
  suffices aux : ∀ t : Finset ι, t ⊆ s → ∀ D : ℝ, 0 ≤ D →
      (∀ i ∈ t, start i + (p i : ℝ) ≤ D) → ∑ i ∈ t, (p i : ℝ) ≤ D from
    aux s (fun _ hi => hi) C h.nonneg (fun i _ => (h.times i).2)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro sub D hD finish
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi, last⟩ := t.exists_max_image start ht
      have recBound := ih (t.erase i) (Finset.erase_ssubset hi)
        (fun _ hj => sub (Finset.mem_of_mem_erase hj))
      rw [← t.sum_erase_add (fun j => (p j : ℝ)) hi]
      rcases Nat.eq_zero_or_pos (p i) with hz | hp
      · rw [hz, Nat.cast_zero, add_zero]
        exact recBound D hD (fun j hj => finish j (Finset.mem_of_mem_erase hj))
      · -- Every other operation finishes by the last positive start.
        apply le_trans _ (finish i hi)
        apply add_le_add_right
        apply recBound (start i) (h.times i).1
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        rcases Nat.eq_zero_or_pos (p j) with hz | hq
        · rw [hz, Nat.cast_zero, add_zero]
          exact last j hj
        have sep : start j + (p j : ℝ) ≤ start i ∨ start i + (p i : ℝ) ≤ start j := by
          rcases pairs j (sub hj) i (sub hi) hne with hc | hb | hb
          · exact h.separated j i hc hq hp
          · exact Or.inl (h.route j i hb)
          · exact Or.inr (h.route i j hb)
        exact sep.resolve_right (not_le_of_gt
          (lt_of_le_of_lt (last j hj) (lt_add_of_pos_right _ (Nat.cast_pos.mpr hp))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
      exact hD

/-- The total processing time of any finite set of conflicting operations
is a lower bound on the makespan. -/
theorem load_le (h : Feasible p before conflict start C) (s : Finset ι)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → conflict i j) :
    ∑ i ∈ s, (p i : ℝ) ≤ C :=
  h.load_le_of_conflict_or_order s (fun i hi j hj ne => Or.inl (pairs i hi j hj ne))

/-- For a prescribed job, comparability in the route suffices. -/
theorem route_load_le (h : Feasible p before conflict start C) (s : Finset ι)
    (ordered : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → before i j ∨ before j i) :
    ∑ i ∈ s, (p i : ℝ) ≤ C :=
  h.load_le_of_conflict_or_order s (fun i hi j hj ne => Or.inr (ordered i hi j hj ne))

/-- Shared by the machine-load and job-load bounds. -/
theorem fiber_load_le {κ : Type*} [DecidableEq κ]
    (h : Feasible p before conflict start C) (s : Finset ι) (assign : ι → κ)
    (same : ∀ i j, i ≠ j → assign i = assign j → conflict i j) (k : κ) :
    ∑ i ∈ s.filter (fun i => assign i = k), (p i : ℝ) ≤ C := by
  apply h.load_le
  intro i hi j hj ne
  exact same i j ne ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

/-- Total load bound for any subset of operations, even with unused machines. -/
theorem sum_load_le {m : ℕ} (h : Feasible p before conflict start C)
    (s : Finset ι) (assign : ι → Fin m)
    (same : ∀ i j, i ≠ j → assign i = assign j → conflict i j) :
    ∑ i ∈ s, (p i : ℝ) ≤ (m : ℝ) * C := by
  rw [← Finset.sum_fiberwise s assign (fun i => (p i : ℝ))]
  calc
    _ ≤ ∑ _ : Fin m, C := Finset.sum_le_sum fun k _ => h.fiber_load_le s assign same k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem total_load_le [Fintype ι] {m : ℕ} (h : Feasible p before conflict start C)
    (assign : ι → Fin m) (same : ∀ i j, i ≠ j → assign i = assign j → conflict i j) :
    ∑ i, (p i : ℝ) ≤ (m : ℝ) * C :=
  h.sum_load_le Finset.univ assign same

/-- A machine row or a job column can be summed directly, without filtering
the entire operation set. -/
theorem indexed_load_le {κ : Type*} [Fintype κ]
    (h : Feasible p before conflict start C) (op : κ → ι) (inj : Function.Injective op)
    (same : ∀ i j, i ≠ j → conflict (op i) (op j)) :
    ∑ i, (p (op i) : ℝ) ≤ C := by
  classical
  have bound : ∑ i ∈ Finset.univ.image op, (p i : ℝ) ≤ C := by
    apply h.load_le
    intro i hi j hj ne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
    exact same x y (fun e => ne (congrArg op e))
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)] at bound
  exact bound

end ShopModel.Feasible
