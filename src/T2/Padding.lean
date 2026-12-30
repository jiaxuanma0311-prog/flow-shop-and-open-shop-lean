import T2.Clock
namespace FinalT2.Export
open SharpFlow SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.PortPoly CheckWork
open FinalT2.Path
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
variable {D : Class} {M : Native D}

def line (xs : List ℕ) : W := seq (xs.map W.nat)
def marked (axis data : W) : W := seq (axis.list.filter fun i => decide (i ∈ data.list))
def missing (axis data : W) : W := seq (axis.list.filter fun i => !decide (i ∈ data.list))
def more (axis data size : W) : W :=
  seq ((missing axis data).list.take (size.num-(marked axis data).list.length))
def complete (axis data size : W) : W := seq ((axis.list.filter fun i =>
  decide (i ∈ data.list) || decide (i ∈ (more axis data size).list)).take size.num)

theorem complete_cost {A B C : W → W} (ha : M.poly A) (hb : M.poly B) (hc : M.poly C) :
    M.poly (fun w => complete (A w) (B w) (C w)) := by
  have h := M.mem (M.right M.identity) (M.compose (M.left M.identity) hb)
  have pos : M.poly (fun w => marked (A w) (B w)) := M.keep ha h
  have neg : M.poly (fun w => missing (A w) (B w)) := M.keep ha (M.neg h)
  have add : M.poly (fun w => more (A w) (B w) (C w)) := slice_take neg (M.sub hc (M.len pos))
  have all := slice_take (M.keep ha (M.either h (M.mem (M.right M.identity)
    (M.compose (M.left M.identity) add)))) hc
  simp only [W.fst,W.snd,W.ok,list_seq] at all
  exact all

theorem filter_eq (p : W → Bool) (xs : List ℕ) :
    seq ((line xs).list.filter p) = line (xs.filter (fun i => p (.nat i))) := by
  simp only [line,list_seq,List.filter_map,Function.comp_def]

theorem line_mem (a : ℕ) (xs : List ℕ) :
    decide (W.nat a ∈ (line xs).list) = xs.contains a := by
  simp [line, Bool.eq_iff_iff]

theorem complete_ok (J s : ℕ) (xs : List ℕ) :
    complete (ids J) (line xs) (.nat s) = line (pad J s xs) := by
  have h : marked (ids J) (line xs) = line ((List.range J).filter xs.contains) := by
    unfold marked
    change seq ((line _).list.filter _) = _
    rw [filter_eq]
    simp only [line_mem]
  have h' : missing (ids J) (line xs) = line ((List.range J).filter fun i => !(xs.contains i)) := by
    unfold missing
    change seq ((line _).list.filter _) = _
    rw [filter_eq]
    simp only [line_mem]
  unfold complete more
  rw [h,h']
  simp only [ids,line,list_seq,List.length_map,W.num,←List.map_take,List.filter_map,
    Function.comp_def, List.mem_map, W.nat.injEq, exists_eq_right, Path.pad]
  have eq : ∀ (ys : List ℕ) (i : ℕ), ys.contains i = decide (i ∈ ys) := by
    intro ys i
    simp [Bool.eq_iff_iff]
  simp only [eq,funext (eq xs)]

#print axioms complete_cost
#print axioms complete_ok
end FinalT2.Export
