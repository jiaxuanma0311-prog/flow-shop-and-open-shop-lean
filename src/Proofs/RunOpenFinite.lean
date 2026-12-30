import RunOpenCensus
import RunOpenReadout

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

def bars (n : Nat) :=
  (List.range (links n + 1)).map Bar.main ++
  (List.range (steps n)).flatMap (fun t => [Bar.arm t false,.arm t true]) ++
  (List.range (n)).flatMap (fun o => (List.range 5).map (Bar.occ o))

theorem bars_spec {n b} : b ∈ bars n ↔ valid n b := by
  cases b with
  | main q => simp [bars,valid,List.mem_flatMap]; omega
  | arm t a => cases a <;> simp [bars,valid,List.mem_flatMap]
  | occ o r => simp [bars,valid,List.mem_flatMap]; omega

theorem bars_length (n) : (bars n).length = 29 * n + 1 := by
  unfold bars
  rw [List.length_append,List.length_append,flat_length (d:=2) _ _ (by intro; rfl),
    flat_length (d:=5) _ _ (by intro; simp)]
  simp [links,steps]
  omega


variable (i j k : Cl n → Var m)

def stars (v : Var m) :=
  (bars (count i j k v)).flatMap
    (fun b => [Node.center (n:=n) v b,.leaf v b false,.leaf v b true])

def nodes :=
  (allFin m).flatMap (stars i j k) ++ (allFin (n+1)).flatMap (clauseNodes m)

theorem nodes_spec {i j k : Cl n → Var m} {x : Node m n} : x ∈ nodes i j k ↔ live i j k x := by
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


def nodeBound (m n : Nat) := 3*m + 271*(n+1)

theorem stars_total (vs : List (Var m)) :
    (vs.flatMap (stars i j k)).length =
      3*vs.length + 87*(vs.map (count i j k)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons,ih]
    rw [stars,flat_length (d:=3) _ _ (by intro; rfl),bars_length]
    omega

theorem nodes_length : (nodes i j k).length = nodeBound m n := by
  have b : ∀ c : Cl n, (clauseNodes m c).length = 10 := by
    intro c
    unfold clauseNodes
    rw [List.length_cons,flat_length (d:=3) _ _ (by intro; simp),allFin_length]
  rw [nodes,List.length_append,stars_total,total_count,flat_length _ _ b,
    allFin_length,allFin_length,nodeBound,total]
  omega

theorem live_active {x : Node m n} (a : live i j k x) :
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

def indices :=
  distinctList ((nodes i j k).flatMap
    (fun x => (allFin 3).map (fun p => ((side x,number x),p) : Fin 3 → Index)))

theorem indices_size :
    (indices i j k).Nodup ∧ (indices i j k).length ≤ 3 * nodeBound m n := by
  unfold indices
  refine ⟨(distinct_spec _).1,Nat.le_trans (distinct_spec _).2.1 ?_⟩
  rw [flat_length (d:=3) _ _ (by intro; simp),nodes_length,Nat.mul_comm]
  exact Nat.le_refl _

theorem indices_spec (u : Index) : u ∈ indices i j k ↔ activeVertex (graph i j k) u.1 := by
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


end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
