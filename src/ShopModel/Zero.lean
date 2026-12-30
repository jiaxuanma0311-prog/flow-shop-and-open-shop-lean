import ShopModel.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-! Observation 1. The route relation lists all prescribed pairs, so
restricting it keeps the precedence across a deleted part of a route. -/

namespace ShopModel

variable {ι : Type*} {p : ι → ℕ} {before conflict : ι → ι → Prop} {C : ℝ}

/-- Discard the empty intervals and keep every other start time. -/
theorem Feasible.restrictPositive {s : ι → ℝ} (h : Feasible p before conflict s C) :
    Feasible (fun i : {i // 0 < p i} => p i.val)
      (fun i j => before i.val j.val) (fun i j => conflict i.val j.val)
      (fun i => s i.val) C where
  nonneg := h.nonneg
  times i := h.times i.val
  route i j := h.route i.val j.val
  separated i j := h.separated i.val j.val

variable [Finite ι]

private noncomputable def finishes (p : ι → ℕ) (before : ι → ι → Prop)
    (s : {i // 0 < p i} → ℝ) (i : ι) : Finset ℝ := by
  classical
  letI := Fintype.ofFinite {j // 0 < p j}
  exact insert 0 ((Finset.univ.filter (fun j : {j // 0 < p j} => before j.val i)).image
    (fun j => s j + (p j.val : ℝ)))

variable {s : {i // 0 < p i} → ℝ}

private theorem mem_finishes {i : ι} {x : ℝ} :
    x ∈ finishes p before s i ↔
      x = 0 ∨ ∃ j : {j // 0 < p j}, before j.val i ∧ s j + (p j.val : ℝ) = x := by
  classical
  simp only [finishes, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

private theorem zero_mem_finishes (i : ι) : 0 ∈ finishes p before s i :=
  mem_finishes.mpr (Or.inl rfl)

/-- Restore a zero operation at the latest completion of a positive
predecessor, or at zero if there are no such predecessors. -/
noncomputable def restoreZero (p : ι → ℕ) (before : ι → ι → Prop)
    (s : {i // 0 < p i} → ℝ) (i : ι) : ℝ :=
  if hi : 0 < p i then s ⟨i, hi⟩
  else (finishes p before s i).max' ⟨0, zero_mem_finishes i⟩

theorem restoreZero_pos {i : ι} (hi : 0 < p i) :
    restoreZero p before s i = s ⟨i, hi⟩ := dif_pos hi

private theorem restoreZero_mem {i : ι} (hi : ¬ 0 < p i) :
    restoreZero p before s i ∈ finishes p before s i := by
  unfold restoreZero
  rw [dif_neg hi]
  exact Finset.max'_mem _ _

private theorem le_restoreZero {i : ι} {x : ℝ} (hi : ¬ 0 < p i)
    (hx : x ∈ finishes p before s i) : x ≤ restoreZero p before s i := by
  unfold restoreZero
  rw [dif_neg hi]
  exact Finset.le_max' _ _ hx

/-- Open shops have no prescribed predecessors. -/
theorem restoreZero_no_predecessor {i : ι} (hi : p i = 0)
    (hn : ∀ j, ¬ before j i) : restoreZero p before s i = 0 := by
  rcases mem_finishes.mp (restoreZero_mem (p := p) (s := s) (before := before)
    (i := i) (by simp [hi])) with hz | ⟨j, hj, _⟩
  · exact hz
  · exact (hn j.val hj).elim

/-- A maximum of finitely many integral completion times is integral. -/
theorem restoreZero_integral (before : ι → ι → Prop)
    (hs : ∀ i, ∃ t : ℕ, s i = (t : ℝ)) (i : ι) :
    ∃ t : ℕ, restoreZero p before s i = (t : ℝ) := by
  by_cases hi : 0 < p i
  · rw [restoreZero_pos hi]
    exact hs _
  rcases mem_finishes.mp (restoreZero_mem (before := before) (s := s) hi)
    with hz | ⟨j, _, hj⟩
  · exact ⟨0, by rw [hz, Nat.cast_zero]⟩
  · obtain ⟨t, ht⟩ := hs j
    exact ⟨t + p j.val, by rw [← hj, ht, Nat.cast_add]⟩

/-- Restore all empty intervals. Transitivity alone suffices for the
order argument, in particular for the strict order along each route. -/
theorem Feasible.restoreZero
    (h : Feasible (fun i : {i // 0 < p i} => p i.val)
      (fun i j => before i.val j.val) (fun i j => conflict i.val j.val) s C)
    (ht : Transitive before) :
    Feasible p before conflict (ShopModel.restoreZero p before s) C := by
  -- Every positive predecessor finishes before the restored start.
  have lower (i : ι) (x : ℝ) (hx : x ∈ finishes p before s i) :
      x ≤ ShopModel.restoreZero p before s i := by
    by_cases hi : 0 < p i
    · rw [restoreZero_pos hi]
      rcases mem_finishes.mp hx with rfl | ⟨j, hj, rfl⟩
      · exact (h.times _).1
      · exact h.route j ⟨i, hi⟩ hj
    · exact le_restoreZero hi hx
  refine ⟨h.nonneg, ?_, ?_, ?_⟩
  · intro i
    refine ⟨lower i 0 (zero_mem_finishes i), ?_⟩
    by_cases hi : 0 < p i
    · rw [restoreZero_pos hi]
      exact (h.times ⟨i, hi⟩).2
    rw [Nat.eq_zero_of_not_pos hi, Nat.cast_zero, add_zero]
    rcases mem_finishes.mp (restoreZero_mem (before := before) (s := s) hi)
      with hz | ⟨j, _, hj⟩
    · exact hz.le.trans h.nonneg
    · exact hj.ge.trans (h.times j).2
  · intro i j hij
    apply lower
    by_cases hi : 0 < p i
    · rw [restoreZero_pos hi]
      exact mem_finishes.mpr (Or.inr ⟨⟨i, hi⟩, hij, rfl⟩)
    rw [Nat.eq_zero_of_not_pos hi, Nat.cast_zero, add_zero]
    rcases mem_finishes.mp (restoreZero_mem (before := before) (s := s) hi)
      with hz | ⟨k, hk, he⟩
    · exact mem_finishes.mpr (Or.inl hz)
    · exact mem_finishes.mpr (Or.inr ⟨k, ht hk hij, he⟩)
  · intro i j hij hi hj
    rw [restoreZero_pos hi, restoreZero_pos hj]
    exact h.separated ⟨i, hi⟩ ⟨j, hj⟩ hij hi hj

/-- Observation 1, as equality of the feasible deadline sets. This also
covers an empty set of positive operations and negative deadlines. -/
theorem achievable_iff_positive (p : ι → ℕ) (before conflict : ι → ι → Prop)
    (C : ℝ) (ht : Transitive before) :
    Achievable p before conflict C ↔
      Achievable (fun i : {i // 0 < p i} => p i.val)
        (fun i j => before i.val j.val) (fun i j => conflict i.val j.val) C := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨_, h.restrictPositive⟩
  · rintro ⟨s, h⟩
    exact ⟨_, Feasible.restoreZero (p := p) (before := before) (conflict := conflict) h ht⟩

end ShopModel
