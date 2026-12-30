import T1.Final
import T1.Addresses
import T1.SinglePass

namespace FinalT1
open Finset
noncomputable section

namespace Shop
variable (s : Shop) (v : Bool) (li : Li)

/-- A single traversal computes each partition. The finite layouts have
representatives, dense addresses and one write per occupied entry. -/
def Realized : Prop :=
  Cost.routeList s = (Cost.records s).reverse ∧
  (∀ i, (∑ j ∈ range s.q, 3*(Cost.powers j).1 * Cost.sweepLabels s v j i) = s.initial (s.e v) i) ∧
  Cost.loadBill s + Cost.lengthCost s v + 20*(s.q+8) + Cost.sweepBill s v ≤ Cost.inputCost s v ∧
  (∀ j < s.q, let y := s.x v li (j+1)
    (∀ i, (s.job i.val,Cost.sweepLabels s v j i) = s.block (s.e v) j i) ∧
    (∀ t ∈ s.events v j,
      (s.address v j y t).1 < s.rowCount v li j ∧ (s.address v j y t).2 < s.colCount v li j) ∧
    Set.InjOn (s.address v j y) (s.events v j) ∧
    (∀ r b, s.scatter v j y (s.events v j).toList r b = FinalT1.entry (s.table v li j) r b) ∧
    s.issue v li j y = s.answer v li j ∧
    s.materialCost v j y (s.x v li j) ≤ s.localWork v li j ∧
    (∀ i, Cost.Fits s (s.x v li j i).toNat ∧
      Cost.Fits s (s.digits v i j).1 ∧ Cost.Fits s (s.digits v i j).2 ∧
      ∀ d ≤ j, Cost.Checks s (y i).toNat (2^d*2^s.e v i) (s.q+8) 0)) ∧
  (s.process v li).frozen = s.z v li ∧
  (s.algorithm v li).bits ≤ (4096*(2+4097*256)^3+li.C*64^li.d)*(Cost.input s)^(23+4*li.d)

theorem realized : s.Realized v li := by
  obtain ⟨pass,_,bill⟩ := Cost.singlePass s v
  obtain ⟨_,_,_,_,_,_,fits,_,_⟩ := Cost.instantiation s v li
  have bound := (s.total v li).1.2.2.2
  refine ⟨Cost.routeList_eq s,Cost.sweep_initial s v,bill,?_,(s.process_spec v li).1,
    bound.trans (Cost.uniform_polynomial _ _ _ (Cost.input_pos s))⟩
  intro j hj
  have h := s.pos_bound v li (j+1) hj
  refine ⟨?_,s.address_in v j _ h,s.write_unique v j _ h,s.scatter_ok v j _ h,
    s.issue_eq v li j _ h,s.materialCost_le v j _ h _ (s.pos_bound v li j hj.le),fits j hj⟩
  intro i
  rw [pass j hj]
  exact (Cost.prefixExecution s v).1 j hj i
end Shop

/-- One external signing procedure is fixed before the instance. -/
theorem complete (li : Li) (s : Shop) :
    (∀ v, s.Realized v li) ∧
    (let r := s.algorithm false li
     let L := Real.log s.m / Real.log 2
     s.Certified li r ∧ (r.finish:ℝ) ≤ 6928902 * s.B * L ∧
       ∀ x U, s.Feasible x U → (r.finish:ℝ) ≤ 6928902 * U * L) ∧
    (let r := s.algorithm true li
     let L := min (s.h:ℝ) (Real.log ((s.r:ℝ)+2) / Real.log 2)
     s.Certified li r ∧ (r.finish:ℝ) ≤ 13857804 * s.B * L ∧
       ∀ x U, s.Feasible x U → (r.finish:ℝ) ≤ 13857804 * U * L) :=
  ⟨fun v => s.realized v li,theorem1 li s,corollary1 li s⟩

end
end FinalT1
