import GameAverage

namespace FlowShop.Game.Slice

variable {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]

/-- Fixing the linear form leaves the second coordinate uniform. -/
theorem z_lin_product (d : A → K) (f : (A → K) → ℝ) (g : K → ℝ) :
    avg (fun t : Seed K A => f t.2 * g (lin d t)) = avg f * avg g := by
  rw [fiber (fun t => f t.2) d g]
  exact avg_mul (avg f) g

theorem z_lin_orthogonal (d : A → K) (f : (A → K) → ℝ) (g : K → ℝ)
    (hg : avg g = 0) :
    avg (fun t : Seed K A => f t.2 * g (lin d t)) = 0 := by
  rw [z_lin_product, hg, mul_zero]

/-- On the fiber where the second form has value b, the first form
is b plus the nonzero difference of the two linear parts applied to z. -/
theorem lin_lin_product {d d' : A → K} (hne : d ≠ d') (f g : K → ℝ) :
    avg (fun t : Seed K A => f (lin d t) * g (lin d' t)) = avg f * avg g := by
  have hc (b : K) : component (fun t => f (lin d t)) d' b = avg f := by
    have he (z : A → K) : lin d (b - dot d' z, z) = b + dot (d - d') z := by
      simp only [lin, dot_diff]
      ring
    unfold component
    simp_rw [he]
    exact unif (sub_ne_zero.mpr hne) b f
  rw [fiber (fun t => f (lin d t)) d' g]
  simp_rw [hc]
  exact avg_mul (avg f) g

/-- For distinct directions, centering just the second factor suffices. -/
theorem lin_lin_orthogonal {d d' : A → K} (hne : d ≠ d') (f g : K → ℝ)
    (hg : avg g = 0) :
    avg (fun t : Seed K A => f (lin d t) * g (lin d' t)) = 0 := by
  rw [lin_lin_product hne, hg, mul_zero]

end FlowShop.Game.Slice
