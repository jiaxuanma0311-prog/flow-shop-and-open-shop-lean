import T1.Total

namespace FinalT1
open Finset
noncomputable section

private theorem quality (s : Shop) (v : Bool) (li : Li) (g : ℝ)
    (hc : ((s.classes v).card:ℝ) ≤ g) :
    let r := s.algorithm v li
    s.Certified li r ∧ (r.finish:ℝ) ≤ 2309634 * s.B * g ∧
      ∀ x U, s.Feasible x U → (r.finish:ℝ) ≤ 2309634 * U * g := by
  obtain ⟨ok,le⟩ := s.total v li
  have out : ((s.algorithm v li).finish:ℝ) ≤ 2309634 * s.B * g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2309634*s.B))
    norm_num at le
    exact_mod_cast le
  refine ⟨ok,out,fun x U hx => out.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.lower hx) (by norm_num))
    ((Nat.cast_nonneg _).trans hc)

/-- Theorem 1. Same uniform deterministic procedure on all acyclic instances.
    The resource estimates are included in Certified; x is any real schedule. -/
theorem theorem1 (li : Li) (s : Shop) :
    let r := s.algorithm false li
    let L := Real.log s.m / Real.log 2
    s.Certified li r ∧ (r.finish:ℝ) ≤ 6928902 * s.B * L ∧
      ∀ x U, s.Feasible x U → (r.finish:ℝ) ≤ 6928902 * U * L := by
  obtain ⟨a,b,c⟩ := quality s false li _ (s.classes_m_log false)
  refine ⟨a,b.trans_eq (by ring),fun x U hx => (c x U hx).trans_eq (by ring)⟩

/-- Corollary 1. A single output from the modified rounding, with one
    simultaneous estimate against both parameters of the original input. -/
theorem corollary1 (li : Li) (s : Shop) :
    let r := s.algorithm true li
    let L := min (s.h:ℝ) (Real.log ((s.r:ℝ)+2) / Real.log 2)
    s.Certified li r ∧ (r.finish:ℝ) ≤ 13857804 * s.B * L ∧
      ∀ x U, s.Feasible x U → (r.finish:ℝ) ≤ 13857804 * U * L := by
  obtain ⟨a,b,c⟩ := quality s true li _ s.classes_min_log
  refine ⟨a,b.trans_eq (by ring),fun x U hx => (c x U hx).trans_eq (by ring)⟩

theorem zero (li : Li) (s : Shop) (v : Bool) (h : s.B = 0) :
    (s.algorithm v li).finish = 0 ∧ s.Feasible (fun i => ((s.algorithm v li).starts i:ℝ)) 0 := by
  obtain ⟨ok,b⟩ := s.total v li
  have z : (s.algorithm v li).finish = 0 := by simpa [h] using b
  exact ⟨z,by simpa only [z,Nat.cast_zero] using ok.1⟩

end
end FinalT1
