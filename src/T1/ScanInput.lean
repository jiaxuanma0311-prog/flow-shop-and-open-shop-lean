import T1.LoadScan
import T1.CostPrepare

/-! Combine the two sparse scans, power and nominal-length queries
and integer prefix passes. All input-side bounds apply to the same run. -/
namespace FinalT1.Cost
open Finset
variable (s : Shop) (v : Bool)

/-- The two values b and r are table entries returned by loadScan.
They are read once outside the per-operation queries. -/
def sparseChoices :=
  let a := loadScan s
  let b := a.1
  let r := a.2.1
  let t := seek (s.m+1) (2*(r+1)) s.m
  fun i : s.Op =>
    let u := seek (s.p i.val*s.m) b s.m
    if v = true ∧ b < s.p i.val*s.m ∧ u.exponentFound < t.exponentFound then
      (t.exponentFound,t.power,u.steps+14)
    else (u.exponentFound,u.power,u.steps+14)

theorem sparseChoices_eq : sparseChoices s v = selectLengths s v := by
  rw [sparseChoices,loadScan_spec]
  rfl

theorem sparseStored : (fun i => (sparseChoices s v i).1) = stored s v := by
  rw [sparseChoices_eq]
  rfl

noncomputable def inputCost :=
  loadBill s + lengthCost s v + 20*(s.q+8) + prefixCost s v

theorem inputCost_le : inputCost s v ≤ prepare (s.N+1) s.q := by
  have a := loadBudget s
  have b := lengthBudget s v
  have c := prefixBudget s v
  unfold inputCost prepare
  omega

theorem inputExecution :
    (loadScan s).1 = s.B ∧ (loadScan s).2.1 = s.r ∧
    (largest s).exponentFound + 1 = s.q ∧
    (largest s).power = 2^Nat.clog 2 s.m ∧
    (raised s).power = 2^s.ell ∧
    (∀ i : s.Op, (sparseChoices s v i).1 = s.e v i ∧
      (sparseChoices s v i).2.1 = 2^s.e v i) ∧
    (∀ j < s.q, ∀ i, (s.job i.val,labels s v j i) = s.block (s.e v) j i) ∧
    basePos s v = s.initial (s.e v) ∧
    inputCost s v ≤ prepare (s.N+1) s.q := by
  obtain ⟨dim,big,small,noms,_⟩ := lengthExecution s v
  obtain ⟨ks,initial,_⟩ := prefixExecution s v
  rw [loadScan_spec,sparseChoices_eq]
  exact ⟨rfl,rfl,dim,big,small,noms,ks,initial,inputCost_le s v⟩

end FinalT1.Cost
