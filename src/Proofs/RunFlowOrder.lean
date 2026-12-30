import RunFlowScan

/-! Read the sorted list directly. For each position the scan records
    the current group before updating its subtotal. Ties cannot introduce
    any choice into the weights read by that scan. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


def values (w t : Op s → ℕ) (i : ℕ) := ((sorted t).1.map w)[i]?.getD 0

theorem values_eq (w t : Op s → ℕ) : values w t = Greedy.vector w (key t) := by
  funext i
  rw [values,(exact_sort t).1,List.map_ofFn,Greedy.vector]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_ofFn]
    rfl
  · rename_i hi
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)]
    rfl

theorem at_position (t : Op s → ℕ) (u : Op s) (i : ℕ) :
    (sorted t).1[i]? = some u ↔ ((Greedy.enumeration (key t)).symm u).val = i := by
  rw [(exact_sort t).1]
  let e := Greedy.enumeration (key t)
  constructor
  · intro hit
    by_cases hi : i < Fintype.card (Op s)
    · rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_ofFn] at hit
      have a : e ⟨i,hi⟩ = u := Option.some.inj hit
      rw [← a]
      exact congrArg Fin.val (e.symm_apply_apply _)
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)] at hit
      contradiction
  · rintro rfl
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ((Greedy.enumeration (key t)).symm u).isLt),List.getElem_ofFn]
    simp

def groupIndex (L : ℕ) (t : Op s → ℕ) (x : Fin s.m) (k i : ℕ) :=
  let w := (build s).classW x k
  let T := threshold (L-k) * (build s).R
  (counted (values w t) T i).1.1

theorem group_match (L : ℕ) (t : Op s → ℕ) (x : Fin s.m) (u : Op s) (k i : ℕ)
    (pos : (sorted t).1[i]? = some u) (hk : (build s).expn u = k) :
    groupIndex L t x k i = ((build s).rows L (key t) x u).val := by
  rw [← (at_position t u i).mp pos]
  simp only [groupIndex,Paths.rows,hk,values_eq]
  exact (label_cost _ _ _ _).1


end
end FlowShop.RunFlow

