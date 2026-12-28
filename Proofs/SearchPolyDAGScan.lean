import JointAdjExternal
import CurrentCostOpenNative
namespace SharpFlow.Advice.Eliminate.SearchPoly
open Wiring.Ordered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
namespace ReadDAG

def widths (t : List Entry) := (t.map (fun h => h.op.width)).sum

theorem widths_snoc (t : List Entry) (h : Entry) :
    widths (t ++ [h]) = widths t + h.op.width := by simp [widths]

theorem visits_closed (d : ℕ) (t : List Entry) :
    visits d t = widths t + 3*t.length*t.length + 2*t.length +
      6*d*t.length + 3*d + 1 := by
  induction t generalizing d with
  | nil => simp [widths,visits,copyCost]
  | cons h t ih =>
    simp only [visits,copyCost,ih,widths,List.map_cons,List.sum_cons,List.length_cons]
    ring

theorem collect_closed (ask : ℕ → Bool × ℕ) (xs : List ℕ) :
    (Access.collect ask xs).2 = (xs.map (fun j => (ask j).2 + 5)).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp [Access.collect,ih,Nat.add_assoc]

theorem pair_closed (xs : List ℕ) :
    Access.pair xs = (xs[0]?.getD 0,xs[1]?.getD (xs[0]?.getD 0)) := by
  rcases xs with _|⟨a,_|⟨b,l⟩⟩ <;> rfl

theorem marks (A : Access) (xs : List ℕ) :
    ((xs.map (A.fetch A.size.1)).filterMap Access.Row.mark) =
      xs.filter (fun i => (A.kind i).1.2) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.filterMap_cons,ih,Access.fetch,List.filter_cons]
    cases (A.kind a).1.2 <;> rfl

theorem output_eq (A : Access) :
    A.read.1.out = ((List.range A.size.1).filter (fun i => (A.kind i).1.2))[0]?.getD 0 := by
  simp only [Access.read,marks]
  cases (List.filter (fun i => (A.kind i).1.2) (List.range A.size.1)) <;> rfl

theorem range_first (n : ℕ) :
    List.range (n+1) = 0 :: (List.range n).map Nat.succ := by
  apply List.ext_getElem
  · simp
  · intro i h g
    cases i <;> simp

theorem level_closed (G : DAG) (r : ℕ) :
    G.level r = (List.range r).map (fun i =>
      DAG.atDepth (G.m-(r-i)) (G.gate (r-i-1))) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [DAG.level,ih,range_first]
    simp only [List.map_cons,List.map_map,Nat.sub_zero,Nat.add_sub_cancel,
      Function.comp_def,Nat.succ_sub_succ_eq_sub]

theorem layers_closed (G : DAG) (r : ℕ) :
    G.layers r = (List.range r).flatMap (fun _ => G.level G.m) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [DAG.layers,ih,List.range_succ]

end ReadDAG
end SharpFlow.Advice.Eliminate.SearchPoly

