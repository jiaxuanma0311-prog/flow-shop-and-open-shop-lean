import OpenOccurrence

namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding
variable {m n : Nat} (i j k : Cl n → Var m)

theorem path1 (c : Cl n) (p : Port) :
    connected i j k (.leaf (value i j k c p) (.occ (encode c p) 0) true)
      (.path c p 0) (.path1 (value i j k c p)) := by
  constructor <;> simp [net,live,valid,encode_lt,side,bank,odd,frame,pattern,peer,duration,weight]

theorem path2 (c : Cl n) (p : Port) :
    connected i j k (.path c p 0) (.path c p 1) (.path2 (value i j k c p)) := by
  constructor <;> simp [net,live,side,odd,frame,pattern,peer,duration,weight]

theorem path3 (c : Cl n) (p : Port) :
    connected i j k (.path c p 1) (.path c p 2) (.path3 (value i j k c p)) := by
  constructor <;> simp [net,live,side,odd,frame,pattern,peer,duration,weight,value]

theorem readout (c : Cl n) (p : Port) :
    connected i j k (.path c p 2) (.clause c) (.readout c p) := by
  constructor <;> simp [net,live,side,odd,frame,pattern,peer,duration,weight]
  exact port_cases p

def readEdge (m : Nat) (c : Cl n) (p : Port) := op (m:=m) (.path c p 2) (.clause c)

theorem end_at (c : Cl n) (p : Port) :
    EndAt (graph i j k) (root n (value i j k c p)) (readEdge m c p) := by
  have a := path1 i j k c p
  have b := path2 i j k c p
  have d := path3 i j k c p
  have e := readout i j k c p
  unfold readEdge
  exact ⟨_,_,op (m:=m) (.leaf (value i j k c p) (.occ (encode c p) 0) true) (.path c p 0),
    op (m:=m) (.path c p 0) (.path c p 1),op (m:=m) (.path c p 1) (.path c p 2),
    occurrence i j k (value i j k c p) (encode_lt c p),
    a.weight_at,b.weight_at,d.weight_at,e.weight_at,meet_op _ (by simp),
    meet_rev a.diff (by simp),meet_rev b.diff (by simp),meet_rev d.diff (by simp)⟩

theorem three (c : Cl n) : Three (readEdge m c 0) (readEdge m c 1) (readEdge m c 2) := by
  have d (p : Port) : side (Node.path (m:=m) c p 2) ≠ side (Node.clause (m:=m) c) := by
    simp [side,odd]
  exact ⟨meet_right (d 0) (d 1) (by simp),meet_right (d 1) (d 2) (by simp),
    meet_right (d 0) (d 2) (by simp)⟩

theorem contains : Contains (graph i j k) i j k := by
  refine ⟨root n,?_⟩
  intro c
  exact ⟨_,_,_,end_at i j k c 0,end_at i j k c 1,end_at i j k c 2,three (m:=m) c⟩

theorem heavy (z : Vertex) (h : ∃ e, Touch z e ∧ 0 < graph i j k e) :
    (∃ e, Touch z e ∧ 3 ≤ graph i j k e) ∨
    (∃ e f, Touch z e ∧ Touch z f ∧ e ≠ f ∧ 2 ≤ graph i j k e ∧ 2 ≤ graph i j k f) := by
  obtain ⟨e,t,p⟩ := h
  let g := net i j k
  obtain ⟨x,y,rfl,_,u⟩ := g.incident i j k t p
  have a : live x := u.left
  cases x with
  | center v b =>
    have q := marked_star i j k v (b:=b) a true
    exact Or.inl ⟨_,g.touch_rev q.diff,Nat.le_of_eq q.weight_at.symm⟩
  | leaf v b d =>
    have q := marked_star i j k v (b:=b) a d
    exact Or.inl ⟨_,g.touch (.leaf v b d) (.center v b),Nat.le_of_eq q.weight_at.symm⟩
  | path c p d =>
    change d ≤ 2 at a
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · refine Or.inl ⟨_,g.touch (.path c p 0) (.path c p 1),?_⟩
      exact Nat.le_trans (show 3 ≤ 4 by decide) (Nat.le_of_eq (path2 i j k c p).weight_at.symm)
    · refine Or.inl ⟨_,g.touch_rev (path2 i j k c p).diff,?_⟩
      exact Nat.le_trans (show 3 ≤ 4 by decide) (Nat.le_of_eq (path2 i j k c p).weight_at.symm)
    · exact Or.inr ⟨_,_,g.touch_rev (path3 i j k c p).diff,g.touch (.path c p 2) (.clause c),
        (meet_rev (m:=m) (x:=.path c p 1) (y:=.path c p 2) (z:=.clause c)
          (path3 i j k c p).diff (by simp)).1,
        Nat.le_of_eq (path3 i j k c p).weight_at.symm,
        Nat.le_of_eq (readout i j k c p).weight_at.symm⟩
  | clause c =>
    exact Or.inr ⟨_,_,g.touch_rev (readout i j k c 0).diff,g.touch_rev (readout i j k c 1).diff,
      (three (m:=m) c).1.1,Nat.le_of_eq (readout i j k c 0).weight_at.symm,
      Nat.le_of_eq (readout i j k c 1).weight_at.symm⟩

theorem matrix_gap (T : Nat) :
    (∃ s, Base (graph i j k) T s) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) :=
  base_gap ((net i j k).layout i j k) (contains i j k) ⟨0,by omega⟩ T

end FlowShop.OpenShop.Global.Assembly.Construction
