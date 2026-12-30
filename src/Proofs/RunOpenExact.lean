import RunOpenBijection
import RunOpenNodes

/-! Exact dimension of the six-copy matrix. Distinctness of all the
    original vertices makes the final duplicate-removal pass redundant. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


theorem bars_nd (t : Nat) : (bars t).Nodup := by
  unfold bars
  apply join_nd
  · apply join_nd
    · exact injective_list _ List.nodup_range (fun _ _ _ _ eq => Bar.main.inj eq)
    · apply flat_nd _ _ List.nodup_range
      · intro q; simp
      · intro x y ne u hu v hv
        simp at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [ne]
    · intro u hu v hv
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,mem⟩ := List.mem_flatMap.mp hv
      simp at mem
      rcases mem with rfl|rfl <;> simp
  · apply flat_nd _ _ List.nodup_range
    · intro x
      exact injective_list _ List.nodup_range (fun _ _ _ _ eq => (Bar.occ.inj eq).2)
    · intro x y ne u hu v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      simp [ne]
  · intro u hu v hv
    obtain ⟨q,_,mem⟩ := List.mem_flatMap.mp hv
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp hu with a|b
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
      simp
    · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp b
      simp at h
      rcases h with rfl|rfl <;> simp

variable (i j k : Cl n → Var m)

theorem stars_nd (v : Var m) : (stars i j k v).Nodup := by
  apply flat_nd _ _ (bars_nd _)
  · intro b; simp
  · intro x y ne u hu w hw
    simp at hu hw
    rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> simp [ne]

theorem clause_nd (m : Nat) (c : Cl n) : (clauseNodes m c).Nodup := by
  rw [clauseNodes,List.nodup_cons]
  refine ⟨by simp [List.mem_flatMap],?_⟩
  apply flat_nd _ _ (vars_nd _)
  · intro x
    exact injective_list _ List.nodup_range (fun _ _ _ _ eq => (Node.path.inj eq).2.2)
  · intro x y ne u hu v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    simp [ne]

def variableOf : Node m n → Option (Var m)
  | .center v _ | .leaf v _ _ => some v
  | _ => none

def clauseAt : Node m n → Option (Cl n)
  | .clause c | .path c _ _ => some c
  | _ => none

theorem star_mem (v : Var m) {x : Node m n} (h : x ∈ stars i j k v) :
    variableOf x = some v := by
  obtain ⟨b,_,e⟩ := List.mem_flatMap.mp h
  simp at e
  rcases e with rfl|rfl|rfl <;> rfl

theorem clause_mem (c : Cl n) {x : Node m n} (h : x ∈ clauseNodes m c) :
    clauseAt x = some c ∧ variableOf x = none := by
  rcases List.mem_cons.mp h with rfl|u
  · exact ⟨rfl,rfl⟩
  · obtain ⟨p,_,s⟩ := List.mem_flatMap.mp u
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp s
    exact ⟨rfl,rfl⟩

theorem nodes_nd : (nodes i j k).Nodup := by
  unfold nodes
  apply join_nd
  · apply flat_nd _ _ (vars_nd _) (stars_nd i j k)
    intro x y ne u hu v hv e
    subst v
    exact ne (Option.some.inj ((star_mem _ _ _ _ hu).symm.trans (star_mem _ _ _ _ hv)))
  · apply flat_nd _ _ (vars_nd _) (clause_nd _)
    intro x y ne u hu v hv e
    subst v
    exact ne (Option.some.inj ((clause_mem _ hu).1.symm.trans (clause_mem _ hv).1))
  · intro u hu v hv e
    subst v
    obtain ⟨x,_,a⟩ := List.mem_flatMap.mp hu
    obtain ⟨y,_,b⟩ := List.mem_flatMap.mp hv
    exact Option.noConfusion ((star_mem _ _ _ _ a).symm.trans (clause_mem _ b).2)

theorem copies_nd : (copyIndices (nodes i j k)).Nodup := by
  apply flat_nd _ _ (nodes_nd i j k)
  · intro x
    exact injective_list _ (vars_nd _) (fun _ _ _ _ eq => congrArg Prod.snd eq)
  · intro x y ne u hu v hv e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact ne (number_inj (congrArg (fun j => j.1.2) e))

theorem already_distinct {A : Type} [DecidableEq A] {xs : List A} (nd : xs.Nodup) :
    distinctList xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [distinctList,if_neg no,ih d]

theorem exact_dimension :
    (indices i j k).length = 9*m + 813*(n+1) := by
  change (distinctList (copyIndices (nodes i j k))).length = _
  rw [already_distinct (copies_nd i j k),copy_size,nodeBound]
  omega

#print axioms exact_dimension

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
