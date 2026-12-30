import RunOpenNodes
import RunOpenPorts

/-! A dense array still has quadratic output size. What is linear is
    the number of nodes, the matrix dimension, and the edge list. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work

variable (i j k : Cl n → Var m)

theorem lookup_value (e : Edge) : (findWeight (arrows i j k) e).1 = lookup i j k e := by
  simp only [findWeight,lookup,(scan_spec _ _).1]
  cases (arrows i j k).find? (fun t => decide (t.1 = e)) <;> rfl

theorem load_value (z : Vertex) : (load (arrows i j k) z).1 = getLoad i j k z := by
  simp only [load,walk_values,lookup_value,(unique_spec _).1,same_unique]
  rfl

theorem cell_value (x y : Index) :
    (cell (arrows i j k) x y).1 = makeSquare i j k x y := by
  unfold cell makeSquare table
  cases decodeCell x y <;> dsimp only <;> split <;> simp [cost,lookup_value,load_value]


def buildPorts (xs : List (Node m n)) : Timed Records :=
  let r := walk (portRun i j k) xs
  (r.1.flatten,r.2+r.1.flatten.length)

theorem ports_bound :
    (buildPorts i j k (nodes i j k)).1 = arrows i j k ∧
    (buildPorts i j k (nodes i j k)).2 ≤ nodeBound m n * (81*total n+35) + 4*nodeBound m n := by
  have lim := walk_cost (portRun i j k) (nodes i j k) (fun x => (port_spec i j k x).2)
  rw [nodes_length] at lim
  have eq : (walk (portRun i j k) (nodes i j k)).1.flatten = arrows i j k := by
    simp only [walk_values,(port_spec _ _ _ _).1,arrows,List.flatMap_def]
  refine ⟨eq,?_⟩
  simp only [buildPorts,eq]
  exact Nat.add_le_add lim (arrows_size i j k)

def budgetNodes (m n : Nat) :=
  let S := nodeBound m n
  m*(264*total n+10)+2*S+m+10*(n+1) +
    (S*(81*total n+35)+4*S) + 3*S + 3*S*(3*S) + 3*S*(3*S*(loadBudget (4*S)+1)+1)

def emit : Timed Dense :=
  let ns := nodeRun i j k
  let rs := buildPorts i j k ns.1
  let ys := unique (copyIndices ns.1)
  let out := writeRows rs.1 ys.1
  (out.1,ns.2+rs.2+3*ns.1.length+ys.2+out.2)

theorem emit_spec :
    (emit i j k).1 = materialize (indices i j k) (makeSquare i j k) ∧
    (emit i j k).2 ≤ budgetNodes m n := by
  obtain ⟨a,b⟩ := node_spec i j k
  obtain ⟨d,e⟩ := ports_bound i j k
  obtain ⟨u,w⟩ := copies i j k
  simp only [emit,a,d,u,nodes_length]
  constructor
  · simp only [writeRows,walk_values,cell_value,materialize]
  · have out := write_cost _ _ (indices_size i j k).2 (arrows_size i j k)
    unfold budgetNodes
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add b e) _) w) out

#print axioms emit_spec

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
