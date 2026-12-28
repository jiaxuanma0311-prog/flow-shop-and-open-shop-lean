import CurrentCostOpenNative
import RouteMatchingProvider

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {D : Class} {m : Native D} {n q : ℕ}

/-- A row lists the images of one permutation in order. -/
def row (p : Equiv.Perm (Fin n)) := seq (List.ofFn fun x => W.nat (p x).val)
def book (P : Matchings n q) := seq (List.ofFn fun k => row (P k))
def invert (r : W) := seq ((List.range r.list.length).map fun j =>
  W.nat (r.list.idxOf (W.nat j)))
def extend (a : W) := seq (a.list ++ a.list.map invert)

theorem invert_poly (m : Native D) : m.poly invert := by
  have z := m.map (m.tabs m.identity 1 0)
    (m.pos (m.right m.identity) (m.left m.identity))
  simp only [Nat.one_mul,Nat.add_zero,list_seq,List.map_map,Function.comp_def,W.snd,W.fst] at z
  exact z

theorem extend_poly (m : Native D) : m.poly extend := by
  have z := m.cat m.identity (m.map m.identity (m.compose (m.right m.identity) (invert_poly m)))
  simp only [W.snd,list_seq] at z
  exact z

private theorem at_first (v : W) (xs : List W) (hv : v ∈ xs) :
    ∃ i, ∃ hi : i < xs.length, xs.idxOf v = i ∧ xs[i] = v := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    by_cases h : a = v
    · subst a
      exact ⟨0,by simp,by simp [List.idxOf_cons],rfl⟩
    · obtain ⟨i,hi,ei,eq⟩ := ih (by simpa [Ne.symm h] using hv)
      refine ⟨i+1,by simpa using hi,?_,by simpa using eq⟩
      simp [List.idxOf_cons,h,Ne.symm h,ei]

theorem invert_correct (p : Equiv.Perm (Fin n)) : invert (row p) = row p.symm := by
  simp only [invert,row,list_seq,List.length_ofFn]
  congr 1
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  have il : i < n := by simpa using hi
  let y : Fin n := ⟨i,il⟩
  have mem : W.nat i ∈ List.ofFn (fun x => W.nat (p x).val) :=
    List.mem_ofFn.mpr ⟨p.symm y,by simp [y]⟩
  obtain ⟨a,ha,ea,eq⟩ := at_first _ _ mem
  have al : a < n := by simpa using ha
  rw [List.getElem_ofFn] at eq
  have inv : (⟨a,al⟩ : Fin n) = p.symm y :=
    p.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (W.nat.inj eq))
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,ea]
  exact congrArg W.nat (congrArg Fin.val inv)

theorem extend_correct (P : Matchings n q) :
    extend (book P) = book (q:=q+q) (fun k => direct P k.val) := by
  simp only [extend,book,list_seq]
  congr 1
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  by_cases ih : i < q
  · rw [List.getElem_append_left (by simpa using ih),List.getElem_ofFn,List.getElem_ofFn]
    exact congrArg row (front P ⟨i,ih⟩).symm
  · have lt : i-q < q := by simp only [List.length_ofFn] at hj; omega
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt ih),
      List.getElem_map,List.getElem_ofFn,List.getElem_ofFn,invert_correct]
    have e := back P ⟨i-q,lt⟩
    change direct P (q + (i-q)) = _ at e
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt ih)] at e
    apply congrArg row
    simpa only [List.length_ofFn] using e.symm

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
