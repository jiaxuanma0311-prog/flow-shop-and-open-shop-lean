import RunOpenFinite

/-! Every reserved occurrence is used exactly once. The inverse
    is the actual list lookup performed by the peer function. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

variable {A B : Type}

theorem join_nd {xs ys : List A} (h : xs.Nodup) (k : ys.Nodup)
    (diff : ∀ u ∈ xs, ∀ v ∈ ys, u ≠ v) : (xs++ys).Nodup :=
  List.pairwise_append.mpr ⟨h,k,diff⟩

theorem flat_nd (f : A → List B) (xs : List A) (nd : xs.Nodup)
    (each : ∀ x, (f x).Nodup)
    (disjoint : ∀ x y, x ≠ y → ∀ u ∈ f x, ∀ v ∈ f y, u ≠ v) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply join_nd (each x) (ih tail)
    intro u hu v hv
    obtain ⟨y,mem,inside⟩ := List.mem_flatMap.mp hv
    exact disjoint x y (fun eq => miss (eq ▸ mem)) u hu v inside

theorem places_nd (n : Nat) : (places n).Nodup := by
  unfold places
  apply flat_nd _ _ (vars_nd _)
  · intro c
    exact injective_list _ (vars_nd _) (fun _ _ _ _ eq => congrArg Prod.snd eq)
  · intro x y ne u hu v hv eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact ne (congrArg Prod.fst eq)

theorem rank_index [DecidableEq A] {o : Nat} {xs : List A} {x : A}
    (nd : xs.Nodup) (e : xs[o]? = some x) : rank x xs = o := by
  induction xs generalizing o with
  | nil => simp at e
  | cons y ys ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    cases o with
    | zero =>
      have same : y = x := Option.some.inj e
      simp [rank,same]
    | succ o =>
      rw [List.getElem?_cons_succ] at e
      have diff : x ≠ y := fun h => miss (h ▸ List.mem_of_getElem? e)
      rw [rank,if_neg diff,ih tail e]

variable (i j k : Cl n → Var m)

theorem slot_inverse (v : Var m) (o : Nat) (ho : o < count i j k v) :
    let z := get i j k v o
    value i j k z.1 z.2 = v ∧ slot i j k z.1 z.2 = o := by
  intro z
  have valid : o < (uses i j k v).length := ho
  have eq : (uses i j k v)[o]? = some z := by
    simp only [z,get,List.getElem?_eq_getElem valid,Option.getD_some]
  have mem := List.mem_of_getElem? eq
  have own : value i j k z.1 z.2 = v :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨own,?_⟩
  rw [slot,own]
  exact rank_index ((places_nd n).filter _) eq

theorem place_unique (v : Var m) (o : Nat) (ho : o < count i j k v) :
    ∃ z : Place n, value i j k z.1 z.2 = v ∧ slot i j k z.1 z.2 = o ∧
      ∀ u : Place n, value i j k u.1 u.2 = v → slot i j k u.1 u.2 = o → u = z := by
  obtain ⟨a,b⟩ := slot_inverse i j k v o ho
  refine ⟨get i j k v o,a,b,?_⟩
  intro u left right
  have same := different i j k (left.trans a.symm) (right.trans b.symm)
  exact Prod.ext same.1 same.2

#print axioms place_unique

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
