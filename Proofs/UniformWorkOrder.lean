import UniformWorkQuote
import RouteEmit
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

namespace Machines
noncomputable section

def orderIndex (a v : W) := (a.list.filter fun u => decide (u.fst.num < v.fst.num)).length
def getRecord (a : W) (i : Nat) :=
  (seq (a.list.filter fun v => decide (orderIndex a v = i))).fst

theorem get_poly {u v : W → W} (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => getRecord (u s) (v s).num) := by
  have l := m.left m.identity
  have r := m.right m.identity
  have smaller := m.lt (m.left r) (m.left (m.right l))
  have index := m.len (m.keep (m.compose l hu) smaller)
  have found := m.eq index (m.add (m.compose l hv) (m.const (.nat 0)))
  have out := m.left (m.keep hu found)
  simp only [list_seq,W.nat.injEq,Nat.add_zero] at out
  exact out

private theorem index_count (n i : Nat) (hi : i ≤ n) :
    ((List.range n).filter fun j => decide (j < i)).length = i := by
  induction n,hi using Nat.le_induction with
  | base =>
    rw [List.filter_eq_self.mpr (fun j hj => decide_eq_true (List.mem_range.mp hj))]
    exact List.length_range
  | succ n le ih =>
    simp [List.range_succ,not_lt.mpr le,ih]

variable {n P : Nat} (a : Choices n P)
def item (v : Visit) : W := .pair (.nat (a.key v)) (.pair (.nat v.job) (.nat (a.power v)))
def items : W := seq (a.roster.map (item a))

theorem item_count : (items a).list.length = a.count := by
  simp [items,a.roster_length]

private theorem below (i : Nat) (hi : i < a.count) :
    orderIndex (items a) (item a (a.record i)) = i := by
  let p := fun v : Visit => decide (a.key v < a.key (a.record i))
  simp only [orderIndex,items,list_seq,List.filter_map,List.length_map]
  change (a.roster.filter p).length = i
  have perm : a.ordered.Perm a.roster := List.perm_insertionSort _ _
  rw [← (perm.filter p).length_eq,a.ordered_eq,List.filter_map,List.length_map]
  have e : (List.range a.count).filter (p ∘ a.record) =
      (List.range a.count).filter (fun j => decide (j < i)) := by
    apply List.filter_congr
    intro j hj
    simp only [Function.comp_def,p,a.order (List.mem_range.mp hj) hi]
  rw [e,index_count _ _ hi.le]

theorem get_spec (i : Nat) (hi : i < a.count) :
    getRecord (items a) i = item a (a.record i) := by
  let good := fun v : W => decide (orderIndex (items a) v = i)
  have mem : item a (a.record i) ∈ (items a).list.filter good := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true (below a i hi)⟩
    rw [items,list_seq]
    exact List.mem_map.mpr ⟨_,(a.mem_roster _).mpr (a.get hi).1,rfl⟩
  change (seq ((items a).list.filter good)).fst = _
  cases e : (items a).list.filter good with
  | nil => rw [e] at mem; contradiction
  | cons x xs =>
    have h : x ∈ (items a).list.filter good := by rw [e];simp
    obtain ⟨hx,w⟩ := List.mem_filter.mp h
    rw [items,list_seq] at hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lt,eq⟩ := a.locate ((a.mem_roster v).mp hv)
    have same : a.rank v = i := (below a _ lt).symm.trans
      (by rw [eq]; exact of_decide_eq_true w)
    rw [←same,eq]
    rfl

end
end Machines
end SharpFlow.Advice.Eliminate.UniformWork
