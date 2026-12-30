import PaperLink.Parameters

namespace PaperLink.Flow
open FlowShop.Balance FlowShop.RealTimes
variable {m n : ℕ} (p : Matrix) (hm : 2 ≤ m) (hn : 1 ≤ n)
  (li : FinalT1.Li)

def flowBound (v : Bool) (a : ℝ) : Prop :=
  let s := input p hm hn
  let r := s.algorithm v li
  s.Certified li r ∧
  Rectangular p (tableStart (fun j => (r.starts j : ℝ))) m n r.finish ∧
  ∀ x t, Rectangular p x m n t → (r.finish : ℝ) ≤ a * t

private theorem transfer {v a}
    (hq : PaperLink.Upper.guarantee (input p hm hn) li v a) :
    flowBound p hm hn li v a := by
  obtain ⟨ok, _, _, all⟩ := hq
  refine ⟨ok,(feasible_iff_rectangular p hm hn _ _).mp ok.1,?_⟩
  intro x t hx
  exact all t (((input p hm hn).achievable_iff t).mp
    ⟨_,(rectangular_iff_input_feasible p hm hn x t).mp hx⟩)

/-- Full visits through the machines in order are a specialization of the
    acyclic algorithm with the same objective and the same two parameters. -/
theorem upper_m :
    flowBound p hm hn li false (6928902 * (Real.log m / Real.log 2)) :=
  transfer p hm hn li (Upper.theorem1 _ li)

theorem upper_parameters :
    flowBound p hm hn li true
      (13857804 * min ((FlowShop.Whole.heights (full p hm n)).card : ℝ)
        (Real.log ((FlowShop.Compression.r (full p hm n) : ℝ) + 2) / Real.log 2)) := by
  rw [← height_eq p hm hn, ← variation_eq p hm hn]
  exact transfer p hm hn li (Upper.corollary1 _ li)

end PaperLink.Flow
