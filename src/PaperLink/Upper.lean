import PaperLink.Acyclic
import T1.Final

namespace PaperLink.Upper
open FinalT1
variable (s : Shop) (li : Li)

abbrev meets (t : ℝ) :=
  ShopModel.Achievable s.toRouted.time s.toRouted.before s.toRouted.conflict t

/-- Use the actual vector of integral starts and its recorded makespan.
The running-time certificate refers to this same run. -/
def guarantee (v : Bool) (bound : ℝ) : Prop :=
  let r := s.algorithm v li
  s.Certified li r ∧
  ShopModel.Feasible s.toRouted.time s.toRouted.before s.toRouted.conflict
    (fun i => (r.starts i : ℝ)) (r.finish : ℝ) ∧
  (r.finish : ℝ) ≤ bound * s.B ∧
  ∀ t, meets s t → (r.finish : ℝ) ≤ bound * t

theorem theorem1 : guarantee s li false (6928902 * (Real.log s.m / Real.log 2)) := by
  obtain ⟨ok, h, comp⟩ := FinalT1.theorem1 li s
  refine ⟨ok, (s.feasible_iff _ _).mp ok.1, h.trans_eq (by ring), ?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := (s.achievable_iff t).mpr ht
  exact (comp x t hx).trans_eq (by ring)

theorem corollary1 :
    guarantee s li true (13857804 * min (s.h : ℝ) (Real.log ((s.r : ℝ)+2) / Real.log 2)) := by
  obtain ⟨ok, h, comp⟩ := FinalT1.corollary1 li s
  refine ⟨ok, (s.feasible_iff _ _).mp ok.1, h.trans_eq (by ring), ?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := (s.achievable_iff t).mpr ht
  exact (comp x t hx).trans_eq (by ring)
end PaperLink.Upper
