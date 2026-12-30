import ShopModel.Basic
import Mathlib.Data.Real.Archimedean

namespace ShopModel

variable {ι : Type*} {p : ι → ℕ} {before conflict : ι → ι → Prop}
  {start : ι → ℝ} {C : ℝ}

/-- Every required time difference is integral, so flooring both endpoints
preserves it. This also applies to a zero-duration operation. -/
private theorem floor_gap {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x + n ≤ y) :
    (⌊x⌋₊ : ℝ) + n ≤ (⌊y⌋₊ : ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le, ← Nat.floor_add_natCast hx]
  exact Nat.floor_mono h

/-- Flooring all starting times and the deadline preserves every constraint. -/
theorem Feasible.floor (h : Feasible p before conflict start C) :
    Feasible p before conflict (fun i => (⌊start i⌋₊ : ℝ)) (⌊C⌋₊ : ℝ) where
  nonneg := Nat.cast_nonneg _
  times i := ⟨Nat.cast_nonneg _, floor_gap (h.times i).1 (h.times i).2⟩
  route i j hij := floor_gap (h.times i).1 (h.route i j hij)
  separated i j hij hi hj :=
    (h.separated i j hij hi hj).imp (floor_gap (h.times i).1) (floor_gap (h.times j).1)

theorem Achievable.floor (h : Achievable p before conflict C) :
    Achievable p before conflict (⌊C⌋₊ : ℝ) := by
  obtain ⟨_, hs⟩ := h
  exact ⟨_, hs.floor⟩

/-- A least deadline exists as soon as some deadline is feasible. It is
attained with natural starting times and is optimal over real schedules.
No finiteness or nonemptiness assumption on the operations is needed. -/
theorem exists_integral_optimum (h : ∃ C, Achievable p before conflict C) :
    ∃ (T : ℕ) (s : ι → ℕ), Feasible p before conflict (fun i => (s i : ℝ)) (T : ℝ) ∧
      ∀ C : ℝ, Achievable p before conflict C → (T : ℝ) ≤ C := by
  classical
  have hn : ∃ t : ℕ, Achievable p before conflict (t : ℝ) := by
    obtain ⟨C, hC⟩ := h
    exact ⟨⌊C⌋₊, hC.floor⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hn
  refine ⟨Nat.find hn, fun i => ⌊s i⌋₊, ?_, ?_⟩
  · simpa only [Nat.floor_natCast] using hs.floor
  · intro C hC
    have hmin : Nat.find hn ≤ ⌊C⌋₊ := Nat.find_min' hn hC.floor
    obtain ⟨_, hs'⟩ := hC
    exact (Nat.cast_le.mpr hmin).trans (Nat.floor_le hs'.nonneg)

end ShopModel
