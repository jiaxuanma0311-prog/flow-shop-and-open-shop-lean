import T4.Nodes
import T4.SatProof
import T4.Occ

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)

def edges : Mac C V → List (Job C V × Nat)
 | .main v r => [(posEnd v r,3),(negEnd g v r,3)]
 | .flip v a r => [(.hub v r,3),(.tap v a r,2)]
 | .fan v a i => [(.inner v a i,3),(.port v a i,1),(.tap v a (2*i),1),(.tap v a (2*i+1),1)]
 | .tail v a i => [(.inner v a i,3),(.port v a (i+1),3)]
 | .a0 o => [(.c0 o,3),(supply g o .u,1),(.first o,2)]
 | .b0 o => [(.c0 o,3),(supply g o .v,1),(supply g o .w,1),(.a1 o,1)]
 | .a2 o => [(.c2 o,3),(supply g o .u,1),(.b1 o,2)]
 | .b2 o => [(.c2 o,3),(supply g o .v,1),(supply g o .w,1)]
 | .mid o => [(.a1 o,3),(.b1 o,3)]
 | .path o => [(.first o,4),(.last o,2)]
 | .clause c => [(.last (c,0),2),(.last (c,1),2),(.last (c,2),2)]

def Edge (m : Mac C V) (j : Job C V) (p : Nat) := mLive g m ∧ (j,p) ∈ edges g m

structure Times (s : Mac C V → Job C V → Nat) (T : Nat) : Prop where
  fin : ∀ {m j p}, Edge g m j p → s m j + p ≤ T
  row : ∀ {m j k p q}, Edge g m j p → Edge g m k q → j ≠ k → Apart (s m j) p (s m k) q
  col : ∀ {m n j p q}, Edge g m j p → Edge g n j q → m ≠ n → Apart (s m j) p (s n j) q

def driver (o : Pos C) (d : Role) : Mac C V :=
  src g (g o.1 o.2).1 (sign g o d) (index g o d)

def Inputs (s : Mac C V → Job C V → Nat) (x : V → Bool) : Prop :=
  ∀ (o : Pos C) (d : Role), Leaf (s (driver g o d) (supply g o d)) ∧
    early (s (driver g o d) (supply g o d)) =
      if d = .u then lit x (g o.1 o.2) else !(lit x (g o.1 o.2))

theorem supply_inj {o p : Pos C} {d e : Role} (h : supply g o d = supply g p e) :
    o = p ∧ d = e := by
  obtain ⟨hv,hs,hi⟩ := Job.port.inj h
  unfold index at hi
  have hr : rank g o = rank g p := by split at hi <;> split at hi <;> omega
  obtain rfl := rank_inj g hv hr
  refine ⟨rfl,?_⟩
  cases d <;> cases e <;> simp_all [sign]

theorem index_lt (o : Pos C) (d : Role) : index g o d < 2*k g (g o.1 o.2).1 := by
  have hr := rank_lt g o
  unfold index; split <;> omega

theorem supply_live (o : Pos C) (d : Role) : jLive g (supply g o d) :=
  (index_lt g o d).le

theorem src_edge (v : V) (a : Bool) (i : Nat) (hi : i ≤ 2*k g v) :
    Edge g (src g v a i) (.port v a i) 3 := by
  cases i with
  | zero => cases a <;> simp [Edge,src,edges,mLive,posEnd,negEnd]
  | succ i => simp [Edge,src,edges,mLive]; omega

theorem supply_edge (o : Pos C) (d : Role) :
    Edge g (driver g o d) (supply g o d) 3 :=
  src_edge g _ _ _ (index_lt g o d).le

end FinalT4
