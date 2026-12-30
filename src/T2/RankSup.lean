import T2.RankBase
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}


def candidates (x : W) : W :=
  seq (x.list.filter (fun y => decide ((x.list.filter (fun z => decide (y.num < z.num))).length = 0)))

def top (x : W) := (row (candidates x) 0).num

theorem top_poly (M : Native D) : M.poly (fun x => W.nat (top x)) := by
  have more := M.keep (M.left M.identity)
    (M.lt (M.right (M.left M.identity)) (M.right M.identity))
  have all := M.keep M.identity (M.eq (M.len more) (M.const (.nat 0)))
  have take := M.key all (M.const (.nat 0)) (M.const .nil)
  have h := M.add take (M.const (.nat 0))
  simpa only [top,row,candidates,W.fst,W.snd,W.num,W.ok,list_seq,W.nat.injEq,Nat.add_zero] using h

theorem mem (x y : W) : y ∈ (candidates x).list ↔
    y ∈ x.list ∧ ∀ z ∈ x.list, z.num ≤ y.num := by
  simp [candidates,List.length_eq_zero_iff,List.filter_eq_nil_iff]

theorem top_correct (n : ℕ) (f : ℕ → ℕ) :
    top (seq ((List.range n).map fun j => W.nat (f j))) = (Finset.range n).sup f := by
  by_cases hn : n = 0
  · subst n
    simp [candidates,top,row,W.num]
  let v := seq ((List.range n).map fun j => W.nat (f j))
  have e (y : W) : y ∈ v.list ↔ ∃ i < n, W.nat (f i) = y := by simp [v]
  have h : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,larger⟩ := Finset.exists_max_image (Finset.range n) f h
  have first : W.nat (f i) ∈ (candidates v).list := by
    refine (mem v _).mpr ⟨(e _).mpr ⟨i,Finset.mem_range.mp hi,rfl⟩,?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := (e z).mp hz
    exact larger _ (Finset.mem_range.mpr hj)
  have head : row (candidates v) 0 ∈ (candidates v).list := by
    unfold row
    cases h : (candidates v).list with
    | nil => simp [h] at first
    | cons => exact List.mem_cons_self
  obtain ⟨hv,all⟩ := (mem _ _).mp head
  obtain ⟨j,hj,hj'⟩ := (e _).mp hv
  change (row (candidates v) 0).num = _
  apply le_antisymm
  · rw [←hj']
    exact Finset.le_sup (f:=f) (Finset.mem_range.mpr hj)
  · apply Finset.sup_le
    intro k hk
    exact all _ ((e _).mpr ⟨k,Finset.mem_range.mp hk,rfl⟩)

theorem sup_poly {u : W → W} {f : W → ℕ → ℕ}
    (hu : M.poly u) (hf : M.poly (fun s => W.nat (f s.fst s.snd.num))) :
    M.poly (fun s => W.nat ((Finset.range (u s).list.length).sup (f s))) := by
  have tab := tabulate (f:=fun w j => W.nat (f w j)) hu hf
  have go := M.compose tab (top_poly M)
  simpa only [top_correct] using go

#print axioms sup_poly
end FinalT2.Rank
