import T1.Execute
import T1.Mass
import T1.OutputCost
import T1.CostWords
import T1.ScanInput

namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (v : Bool) (li : Li)

structure Result where
  starts : Fin s.N → ℕ
  finish : ℕ
  ops : ℕ
  bits : ℕ

/-- Step 4 consumes the frozen labels from one sequence of calls.
The two time columns refer to the same exact computation. -/
def algorithm : s.Result :=
  let h := s.process v li
  let out := Output.execute s (fun i => (Cost.sparseChoices s v i).1) h.frozen
  let a := Cost.inputCost s v + h.localOps + out.cost
  ⟨out.val.1,out.val.2,a+h.liOps, Cost.localBits (Cost.input s) a + h.liBits⟩

def Certified (r : s.Result) : Prop :=
  s.Feasible (fun i => (r.starts i : ℝ)) r.finish ∧
  univ.sup (fun i => r.starts i + s.p i) = r.finish ∧
  (r.ops : ℝ) ≤ Cost.constant li.ω li.M 278528 * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) ∧
  r.bits ≤ Cost.polynomial li.C li.d (Cost.input s)

theorem total :
    let r := s.algorithm v li
    s.Certified li r ∧ r.finish ≤ 162*14257*s.B*(s.classes v).card := by
  let R := fun j : Fin s.q => s.rowCount v li j
  let C := fun j : Fin s.q => s.colCount v li j
  let A := fun j : Fin s.q => (s.answer v li j).ops
  let D := fun j : Fin s.q => (s.answer v li j).bits
  have dim (j : Fin s.q) : R j ≤ s.N*s.q ∧ C j ≤ s.N :=
    s.dims v j.val _ j.isLt
  have op := Cost.resources (s := s) (C := li.C) (d := li.d)
    li.lo li.hi li.pos R C A D (fun j => (dim j).1) (fun j => (dim j).2)
    (fun j => (li_spec li (s.table v li j) (s.legal v j _)).2.1)
    (fun j => (li_spec li (s.table v li j) (s.legal v j _)).2.2 _
      (fun r _ b _ => s.matrix_small v j _ j.isLt r b))
  obtain ⟨frozen,loc,calls,bits⟩ := s.process_spec v li
  have out := Output.output s v li
  have actual := Output.actual s v li
  dsimp only at out actual
  have extra :
      Cost.inputCost s v + (∑ j : Fin s.q, s.localWork v li j.val) +
      (Output.execute s (s.e v) (s.z v li)).cost ≤ Cost.extra s R C :=
    Nat.add_le_add (Nat.add_le_add (Cost.inputCost_le s v)
      (sum_le_sum (fun j _ => s.roundWork_le v li j.val j.isLt))) out.2
  have bitCost := op.2
  unfold Cost.bitTime at bitCost
  have bitMono : ∀ a b, a ≤ b → Cost.localBits (Cost.input s) a ≤ Cost.localBits (Cost.input s) b := by
    intro a b h; unfold Cost.localBits; gcongr
  have sup (i : s.Op) : s.z v li i ≤ 160*s.m :=
    (Nat.div_mul_le_self _ _).trans (s.x_max v li _ (s.lt_q v i).le i)
  have pay := (s.schedule (s.e v) (s.z v li) 14257 (s.route v li) sup
    (fun i => dvd_mul_left _ _) (fun i => (Nat.pow_le_pow_right (by decide : 0 < 2) (s.e_le v i)).trans s.top)
    (s.batch v li)).2
  simp only [algorithm,frozen,loc,calls,bits,Cost.sparseStored,Cost.stored_eq,Certified]
  refine ⟨⟨actual.2.1,actual.1,?_,?_⟩,?_⟩
  · exact (Nat.cast_le.mpr (Nat.add_le_add_right extra (∑ j, A j))).trans op.1
  · exact (Nat.add_le_add_right (bitMono _ _ extra) (∑ j, D j)).trans bitCost
  · rw [out.1]
    exact pay
end
end FinalT1.Shop
