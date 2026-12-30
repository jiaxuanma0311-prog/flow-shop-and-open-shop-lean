import GameAverage

namespace FlowShop.Game.Slice

open Classical

variable {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]

/-- Averaging over the coset through t retains exactly the real components
whose linear forms vanish on S. The corresponding energy identity is eq6. -/
theorem smooth_reconstruct (S : Submodule K (Row K A)) (f : Seed K A → ℝ)
    (zero : ∀ z, avg (fun b => f (b,z)) = 0) (t : Seed K A) :
    smooth (move S) f t =
      ∑ d ∈ Finset.univ.filter (fun d => orthogonal d S), component f d (lin d t) := by
  rw [← reconstruct (smooth (move S) f) (smooth_zero _ _ zero) t, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : orthogonal d S
  · have vanishes (w : S) : lin d (move S w) = 0 :=
      (move_eq S d w).trans (h _ w.property)
    rw [if_pos h, smooth_component]
    simp_rw [vanishes, add_zero, avg_const]
  · rw [if_neg h]
    apply smooth_kill _ _ zero
    intro a
    unfold orthogonal at h
    push_neg at h
    obtain ⟨r, hr, nz⟩ := h
    refine ⟨Equiv.addRight ((a / eval d r) • (⟨r, hr⟩ : S)), ?_⟩
    intro w
    rw [move_eq, move_eq]
    change eval d (w.val + (a / eval d r) • r) = _
    rw [eval_add, eval_smul, div_mul_cancel₀ _ nz]

end FlowShop.Game.Slice
