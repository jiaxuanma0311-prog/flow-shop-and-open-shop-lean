import RunOpenRanks

/-! Exact number of occurrence blocks. The count is over ports, not
    over distinct variables of a clause, so repetitions are counted. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


theorem distinct_ofFn {A : Type} (f : Fin m → A)
    (inj : ∀ u v, f u = f v → u = v) : (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    refine ⟨?_,ih (fun i => f i.succ) ?_⟩
    · intro h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have a := inj _ _ hi
      exact Fin.succ_ne_zero i a
    · intro u v e
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val (inj _ _ e)))

theorem vars_nd (m : Nat) : (allFin m).Nodup :=
  distinct_ofFn _ (fun _ _ e => e)

def freq {A B : Type} [DecidableEq B] (f : A → B) (ps : List A) (v : B) :=
  (ps.filter (fun x => decide (f x = v))).length

theorem insert_freq {A B : Type} [DecidableEq B] (f : A → B)
    (x : A) (ps : List A) (vs : List B) (nd : vs.Nodup) :
    (vs.map (freq f (x::ps))).sum =
      (vs.map (freq f ps)).sum + if f x ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih tail]
    by_cases h : f x = v
    · have e : freq f (x::ps) v = freq f ps v + 1 := by simp [freq,h]
      rw [e]
      simp [h,miss,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have e : freq f (x::ps) v = freq f ps v := by simp [freq,h]
      rw [e]
      simp [h,Nat.add_assoc]

theorem all_freq {A : Type} (f : A → Fin m) (ps : List A) :
    ((allFin m).map (freq f ps)).sum = ps.length := by
  induction ps with
  | nil =>
    generalize allFin m = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp [freq]
  | cons x ps ih =>
    rw [insert_freq f x ps _ (vars_nd _),ih,if_pos (mem_allFin _),List.length_cons]

variable (i j k : Cl n → Var m)

theorem total_count : ((allFin m).map (count i j k)).sum = total n :=
  (all_freq (whereAt i j k) (places n)).trans places_length

theorem list_min {A : Type} (f : A → Nat) (xs : List A)
    (hp : ∀ x, 1 ≤ f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have := hp x
    omega

def Reduced := ∀ v, ∃ c p, value i j k c p = v

theorem reduced_size (h : Reduced i j k) : m ≤ total n := by
  have a (v) : 1 ≤ count i j k v := by
    obtain ⟨c,p,rfl⟩ := h v
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (slot_lt i j k c p)
  have bound := list_min _ (allFin m) a
  rwa [total_count,allFin_length] at bound

#print axioms total_count

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
