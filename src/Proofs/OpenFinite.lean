import OpenReadout

namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding

def allFin (d : Nat) := List.ofFn (fun x : Fin d => x)

@[simp] theorem mem_allFin {d} (x : Fin d) : x ∈ allFin d := by
  simp [allFin,List.mem_ofFn]

@[simp] theorem allFin_length (d : Nat) : (allFin d).length = d := by
  simp [allFin]

theorem flat_length {A B : Type} (xs : List A) (f : A → List B) {d}
    (h : ∀ x, (f x).length = d) : (xs.flatMap f).length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,ih,h,Nat.add_comm]

def bars (n : Nat) :=
  (List.range (links n + 1)).map Bar.main ++
  (List.range (steps n)).flatMap (fun t => [Bar.arm t false,.arm t true]) ++
  (List.range (total n)).flatMap (fun o => (List.range 5).map (Bar.occ o))

theorem bars_spec {n b} : b ∈ bars n ↔ valid n b := by
  cases b with
  | main q => simp [bars,valid,List.mem_flatMap]; omega
  | arm t a => cases a <;> simp [bars,valid,List.mem_flatMap]
  | occ o r => simp [bars,valid,List.mem_flatMap]; omega

theorem bars_length (n) : (bars n).length = 29 * total n + 1 := by
  unfold bars
  rw [List.length_append,List.length_append,flat_length (d:=2) _ _ (by intro; rfl),
    flat_length (d:=5) _ _ (by intro; simp)]
  simp [links,steps]
  omega

def stars (n : Nat) {m} (v : Var m) :=
  (bars n).flatMap (fun b => [Node.center (n:=n) v b,.leaf v b false,.leaf v b true])

def clauseNodes (m : Nat) {n} (c : Cl n) :=
  Node.clause (m:=m) c :: (allFin 3).flatMap
    (fun p => (List.range 3).map (Node.path (m:=m) c p))

def nodes (m n : Nat) :=
  (allFin m).flatMap (stars n) ++ (allFin (n+1)).flatMap (clauseNodes m)

theorem nodes_spec {m n} {x : Node m n} : x ∈ nodes m n ↔ live x := by
  cases x with
  | center v b =>
    simp [nodes,stars,clauseNodes,live,List.mem_flatMap,bars_spec]
  | leaf v b e =>
    cases e <;> simp [nodes,stars,clauseNodes,live,List.mem_flatMap,bars_spec]
  | path c p d =>
    simp [nodes,stars,clauseNodes,live,List.mem_flatMap]
    constructor
    · rintro ⟨_,_,_,h,_,_,rfl⟩
      omega
    · exact fun h => ⟨c,p,d,by omega,rfl,rfl,rfl⟩
  | clause c =>
    simp [nodes,stars,clauseNodes,live,List.mem_flatMap]

def nodeBound (m n : Nat) := m*((29*total n + 1)*3) + (n+1)*10

theorem nodes_length (m n : Nat) : (nodes m n).length = nodeBound m n := by
  have a : ∀ v : Var m, (stars n v).length = (29*total n + 1)*3 := by
    intro v
    unfold stars
    rw [flat_length (d:=3) _ _ (by intro; rfl),bars_length]
  have b : ∀ c : Cl n, (clauseNodes m c).length = 10 := by
    intro c
    unfold clauseNodes
    rw [List.length_cons,flat_length (d:=3) _ _ (by intro; simp),allFin_length]
  rw [nodes,List.length_append,flat_length _ _ a,flat_length _ _ b,allFin_length,
    allFin_length,nodeBound]

variable {m n : Nat} (i j k : Cl n → Var m)

def activeVertex (P : Matrix) (v : Vertex) := ∃ e, Touch v e ∧ 0 < P e

theorem live_active {x : Node m n} (a : live x) :
    activeVertex (graph i j k) ((net i j k).address x) := by
  let g := net i j k
  cases x with
  | center v b =>
    have q := marked_star i j k v (b:=b) a true
    exact ⟨_,g.touch_rev q.diff,Nat.lt_of_lt_of_eq (show 0 < 3 by decide) q.weight_at.symm⟩
  | leaf v b e =>
    have q := marked_star i j k v (b:=b) a e
    exact ⟨_,g.touch (.leaf v b e) (.center v b),
      Nat.lt_of_lt_of_eq (show 0 < 3 by decide) q.weight_at.symm⟩
  | path c p d =>
    change d ≤ 2 at a
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · exact ⟨_,g.touch (.path c p 0) (.path c p 1),
        Nat.lt_of_lt_of_eq (show 0 < 4 by decide) (path2 i j k c p).weight_at.symm⟩
    · exact ⟨_,g.touch_rev (path2 i j k c p).diff,
        Nat.lt_of_lt_of_eq (show 0 < 4 by decide) (path2 i j k c p).weight_at.symm⟩
    · exact ⟨_,g.touch_rev (path3 i j k c p).diff,
        Nat.lt_of_lt_of_eq (show 0 < 2 by decide) (path3 i j k c p).weight_at.symm⟩
  | clause c =>
    exact ⟨_,g.touch_rev (readout i j k c 0).diff,
      Nat.lt_of_lt_of_eq (show 0 < 2 by decide) (readout i j k c 0).weight_at.symm⟩

abbrev Index := Vertex × Fin 3

def distinctList {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | x :: xs => if x ∈ xs then distinctList xs else x :: distinctList xs

theorem distinct_spec {A : Type} [DecidableEq A] (xs : List A) :
    (distinctList xs).Nodup ∧ (distinctList xs).length ≤ xs.length ∧
    ∀ x, x ∈ distinctList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinctList]
  | cons x xs ih =>
    obtain ⟨nd,le,h⟩ := ih
    rw [distinctList,List.length_cons]
    split
    · rename_i u
      refine ⟨nd,by omega,?_⟩
      intro y
      rw [h,List.mem_cons]
      exact ⟨Or.inr,fun a => a.elim (fun e => e.symm ▸ u) id⟩
    · rename_i u
      simp [nd,h,le,u]

def indices (m n : Nat) :=
  distinctList ((nodes m n).flatMap
    (fun x => (allFin 3).map (fun p => ((side x,number x),p) : Fin 3 → Index)))

theorem indices_size (m n : Nat) :
    (indices m n).Nodup ∧ (indices m n).length ≤ 3 * nodeBound m n := by
  unfold indices
  refine ⟨(distinct_spec _).1,Nat.le_trans (distinct_spec _).2.1 ?_⟩
  rw [flat_length (d:=3) _ _ (by intro; simp),nodes_length,Nat.mul_comm]
  exact Nat.le_refl _

theorem indices_spec (u : Index) : u ∈ indices m n ↔ activeVertex (graph i j k) u.1 := by
  rw [indices,(distinct_spec _).2.2,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,w⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp w
    exact live_active i j k (nodes_spec.mp hx)
  · obtain ⟨z,t⟩ := u
    rintro ⟨e,te,pe⟩
    obtain ⟨x,_,hx,_,a⟩ := (net i j k).incident i j k te pe
    exact ⟨x,nodes_spec.mpr a.left,List.mem_map.mpr
      ⟨t,mem_allFin t,Prod.ext hx.symm rfl⟩⟩

end FlowShop.OpenShop.Global.Assembly.Construction
