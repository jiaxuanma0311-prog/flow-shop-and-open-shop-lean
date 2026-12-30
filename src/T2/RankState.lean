import T2.RankUpdate
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}


variable {m n : ℕ} {p ρ t p' ρ' t' : Grid}

theorem intTable_congr (h : Quote.Same m n t t') :
    intTable m n t = intTable m n t' := by
  unfold intTable ArrayPlan.table
  apply congrArg seq
  apply List.map_congr_left
  intro i hi
  apply congrArg seq
  apply List.map_congr_left
  intro j hj
  rw [h i j (List.mem_range.mp hi) (List.mem_range.mp hj)]

theorem step_congr (hp : Quote.Same m n p p') (hr : Quote.Same m n ρ ρ')
    (ht : Quote.Same m n t t') :
    Quote.Same m n (Order.step n p ρ t) (Order.step n p' ρ' t') := by
  intro i j hi hj
  apply congrArg₂ max
  · rw [ht (i-1) j (by omega) hj, hp (i-1) j (by omega) hj]
  · apply Finset.sup_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hr i j hi hj,hr i k hi hk',ht i k hi hk',hp i k hi hk']

theorem steps_congr (hp : Quote.Same m n p p') (hr : Quote.Same m n ρ ρ') (k : ℕ) :
    Quote.Same m n (Order.steps n p ρ k) (Order.steps n p' ρ' k) := by
  induction k with
  | zero => exact fun _ _ _ _ => rfl
  | succ k ih => exact step_congr hp hr ih

theorem update_eq (s : W) (k : ℕ) :
    update s (current s k) = current s (k+1) := by
  apply intTable_congr
  apply step_congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact fun _ _ hi hj => read_int _ hi hj

#print axioms update_eq
end FinalT2.Rank
