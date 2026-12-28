import TailParamsOpenMain

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting ArrayPlan
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D NP : Class} {M : Native D} {d : ℕ}

/-- An implementation may leave arbitrary placeholders at zero visits.
    Fill them before applying the maximum computation. -/
def repair (x : W) : W :=
  seq ((List.range x.fst.list.length).map fun i =>
    seq ((List.range (row x.fst i).list.length).map fun j =>
      if Quoting.cell x.fst i j = 0 then W.pair (.nat 0) (.nat 1)
      else ArrayPlan.get x.snd i j))

theorem repair_poly (M : Native D) : M.poly repair := by
  have input := M.left (M.left M.identity)
  have times := M.right (M.left (M.left M.identity))
  have i := M.right (M.left M.identity)
  have j := M.right M.identity
  have dur := M.key (M.key (M.left (M.left (M.left M.identity))) i (M.const .nil)) j (M.const .nil)
  have atTime := M.key (M.key times i (M.const .nil)) j (M.const .nil)
  have term := M.branch (M.le dur (M.const (.nat 0)))
    (M.const (.pair (.nat 0) (.nat 1))) atTime
  have perRow := M.map (M.tabs (M.key input (M.right M.identity) (M.const .nil)) 1 0) term
  have all := M.map (M.tabs (M.left M.identity) 1 0) perRow
  unfold repair
  simpa only [one_mul,Nat.add_zero,list_seq,List.map_map,Function.comp_def,W.fst,W.snd,W.num,
    W.ok,decide_eq_true_eq,Nat.le_zero,Quoting.cell,row,ArrayPlan.get] using all

private theorem of_range (f : ℕ → W) (d : ℕ) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i) := by
  apply List.ext_getElem
  · simp
  intro i _ _
  simp

def fill (Q v : Array2 d) (k : ℕ) : Array2 d := fun i j => if Q i j = 0 then k else v i j

theorem repair_ok (Q u v : Array2 d) :
    repair (.pair (codeDense (rows Q)) (starts u v)) = starts (fill Q u 0) (fill Q v 1) := by
  have sh := square Q
  have len (i : Fin d) : (row (encDense (dense Q)) i).list.length = d := by
    obtain ⟨r,e,h⟩ := sh.2 i i.isLt
    rw [row_size,e]
    exact h
  rw [←dense_code]
  simp only [repair,W.fst,W.snd,enc_size,sh.1,of_range,starts]
  apply congrArg seq
  apply congrArg (List.ofFn (n:=d))
  funext i
  rw [len i]
  apply congrArg seq
  apply congrArg (List.ofFn (n:=d))
  funext j
  have h := read_starts u v i j
  unfold starts at h
  rw [at_cell,cell,h]
  simp only [fill]
  split <;> rfl

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold.OpenShop
