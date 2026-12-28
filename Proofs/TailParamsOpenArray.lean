import TailParamsFinish

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting ArrayPlan
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D NP : Class} {M : Native D} {d : ℕ}

/-- Exact input format of the open shop Karp reduction. -/
def dense (Q : Array2 d) : Quote.Dense := ((rows Q).map List.toArray).toArray

theorem dense_code (Q : Array2 d) : encDense (dense Q) = codeDense (rows Q) := by
  simp [dense,encDense,encQuoteRow,codeDense,codeList,List.map_map,Function.comp_def]
  rfl

theorem square (Q : Array2 d) : Quote.Shape d d (dense Q) := by
  refine ⟨by simp [dense,rows],?_⟩
  intro i hi
  refine ⟨(List.ofFn (Q ⟨i,hi⟩)).toArray,?_,by simp⟩
  simp [dense,rows,List.getElem?_ofFn,hi]

theorem cell (Q : Array2 d) (i j : Fin d) : Quote.read (dense Q) i j = Q i j := by
  simp [Quote.read,dense,rows,List.getElem?_ofFn,i.isLt,j.isLt]

/-- Output rows consist of pairs of binary integers. -/
def starts (u v : Array2 d) : W :=
  seq (List.ofFn fun i => seq (List.ofFn fun j => .pair (.nat (u i j)) (.nat (v i j))))

theorem read_starts (u v : Array2 d) (i j : Fin d) :
    ArrayPlan.get (starts u v) i j = .pair (.nat (u i j)) (.nat (v i j)) := by
  simp [ArrayPlan.get,row,starts,List.getElem?_ofFn,i.isLt,j.isLt]

def times (u v : Array2 d) (i j : Fin d) : ℝ := (u i j : ℝ)/v i j

def tape (Q u v : Array2 d) := W.pair (encDense (dense Q)) (starts u v)

theorem member (Q u v : Array2 d) (z : W) :
    z ∈ (entries (tape Q u v)).list ↔
      ∃ i j : Fin d, ArrayPlan.finish (tape Q u v) i j = z := by
  rw [tape,membership (square Q)]
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,rfl⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,i.isLt,j.isLt,rfl⟩

theorem finish_eq (Q u v : Array2 d) (i j : Fin d) (pos : 0 < v i j) :
    0 < (ArrayPlan.finish (tape Q u v) i j).snd.num ∧
    val (ArrayPlan.finish (tape Q u v) i j) = times u v i j + Q i j := by
  have e : 0 < (ArrayPlan.get (starts u v) i j).snd.num := by
    rw [read_starts]
    exact pos
  refine ⟨e,(finish_val (a:=dense Q) e).trans ?_⟩
  rw [cell,read_starts]
  rfl

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
