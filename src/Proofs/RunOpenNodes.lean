import RunOpenQueries

/-! Count the local occurrence lists first. Generate the actual star
    triples once, then use the resulting node list for both axes. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


variable (i j k : Cl n → Var m)

def starRun (v : Var m) : Timed (List (Node m n)) :=
  let x := getCount i j k v
  let layers := bars x.1
  let out := layers.flatMap (fun b =>
    [Node.center (n:=n) v b, .leaf v b false, .leaf v b true])
  (out,x.2 + 6 * layers.length + out.length)

theorem star_spec (v : Var m) :
    (starRun i j k v).1 = stars i j k v ∧ (starRun i j k v).2 ≤ 264*total n + 9 := by
  obtain ⟨a,b⟩ := count_spec i j k v
  have e := count_le i j k v
  simp only [starRun,stars,a,bars_length]
  refine ⟨trivial,?_⟩
  rw [flat_length (d:=3) _ _ (by intro; rfl),bars_length]
  omega

def nodeRun : Timed (List (Node m n)) :=
  let c := walk (starRun i j k) (allFin m)
  let xs := c.1.flatten ++ (allFin (n+1)).flatMap (clauseNodes m)
  (xs,c.2 + 2*xs.length + m + 10*(n+1))

theorem node_spec :
    (nodeRun i j k).1 = nodes i j k ∧
    (nodeRun i j k).2 ≤ m*(264*total n+10)+2*nodeBound m n+m+10*(n+1) := by
  have w := walk_cost (starRun i j k) (allFin m) (fun v => (star_spec i j k v).2)
  rw [allFin_length,show 264*total n+9+1=264*total n+10 by omega] at w
  have same : (nodeRun i j k).1 = nodes i j k := by
    simp only [nodeRun,walk_values,(star_spec _ _ _ _).1,nodes,List.flatMap_def]
  refine ⟨same,?_⟩
  have h := (congrArg List.length same).trans (nodes_length i j k)
  simp only [nodeRun] at h ⊢
  rw [h]
  omega

def copyIndices (xs : List (Node m n)) :=
  xs.flatMap (fun x =>
    (allFin 3).map (fun p => ((side x,number x),p) : Fin 3 → Index))

theorem copy_size : (copyIndices (nodes i j k)).length = 3*nodeBound m n := by
  rw [copyIndices,flat_length (d:=3) _ _ (by intro; simp),nodes_length,Nat.mul_comm]

theorem copies :
    (unique (copyIndices (nodes i j k))).1 = indices i j k ∧
    (unique (copyIndices (nodes i j k))).2 ≤ 3*nodeBound m n * (3*nodeBound m n) := by
  have u := unique_spec (copyIndices (nodes i j k))
  rw [copy_size] at u
  exact u

#print axioms node_spec

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
