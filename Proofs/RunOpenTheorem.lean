import RunOpenBuild

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

variable (i j k : Cl n → Var m)

theorem entry_bound (x y : Index) : square i j k x y ≤ 4 := by
  have bound (e : Edge) : graph i j k e ≤ 4 := by
    change duration ((net i j k).label i j k e) ≤ 4
    cases (net i j k).label i j k e <;> simp [duration]
  have lim (a : Op) : cost (graph i j k) (padLoad i j k) a ≤ 4 := by
    cases a with
    | old _ _ e => exact bound e
    | add v j' t =>
      change (if t < 6 - padLoad i j k v then 1 else 0) ≤ 4
      split <;> decide
  unfold square table
  dsimp only
  split
  · exact lim _
  · decide

theorem positive_dimension : 0 < (indices i j k).length := by
  let c : Cl n := ⟨0,by omega⟩
  let u : Index := ((side (Node.clause (m:=m) c), number (Node.clause (m:=m) c)),0)
  have a : u ∈ indices i j k := by
    rw [indices,(distinct_spec _).2.2,List.mem_flatMap]
    exact ⟨.clause c,nodes_spec.mpr (by simp [live]),List.mem_map.mpr ⟨0,mem_allFin _,rfl⟩⟩
  exact List.length_pos_of_mem a

theorem balanced : Balanced (indices i j k) (makeSquare i j k) := by
  rw [makeSquare_eq]
  exact ⟨(indices_size i j k).1,positive_dimension i j k,
    fun _ _ => square_support i j k,entry_bound i j k,load_and_degree i j k⟩

theorem built_gap (T : Nat) :
    (∃ s, Scheduled (makeSquare i j k) T s) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) := by
  rw [makeSquare_eq]
  exact square_gap i j k T

theorem built_optimum :
    (Sat i j k → Best (makeSquare i j k) 6) ∧
    (¬ Sat i j k → Best (makeSquare i j k) 8) := by
  constructor
  · intro h
    exact ⟨(built_gap i j k 6).mpr ⟨by decide,Or.inl h⟩,
      fun T s u => ((built_gap i j k T).mp ⟨s,u⟩).1⟩
  · intro h
    exact ⟨(built_gap i j k 8).mpr ⟨by decide,Or.inr (by decide)⟩,
      fun T s u => ((built_gap i j k T).mp ⟨s,u⟩).2.resolve_left h⟩

theorem approximation_test {a b out s}
    (feasible : Scheduled (makeSquare i j k) out s)
    (approx : ∀ t, Best (makeSquare i j k) t → b*out ≤ a*t)
    (strict : 3*a < 4*b) : out < 8 ↔ Sat i j k := by
  constructor
  · intro u
    exact ((built_gap i j k out).mp ⟨s,feasible⟩).2.resolve_right (by omega)
  · intro sat
    have bound := approx 6 ((built_optimum i j k).1 sat)
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    omega

/-- The finite gap instance, including the sizes of the working lists.
The formula has m variables and n+1 clauses, with repetitions allowed. -/
theorem reduction :
    Balanced (indices i j k) (makeSquare i j k) ∧
    (indices i j k).length ≤ 3 * nodeBound m n ∧
    (arrows i j k).length ≤ 4 * nodeBound m n ∧
    (Sat i j k → Best (makeSquare i j k) 6) ∧
    (¬ Sat i j k → Best (makeSquare i j k) 8) :=
  ⟨balanced i j k,(indices_size i j k).2,arrows_size i j k,built_optimum i j k⟩


theorem linear_reduction :
    Balanced (indices i j k) (makeSquare i j k) ∧
    (indices i j k).length ≤ 9*m + 813*(n+1) ∧
    (arrows i j k).length ≤ 12*m + 1084*(n+1) ∧
    (Sat i j k → Best (makeSquare i j k) 6) ∧
    (¬ Sat i j k → Best (makeSquare i j k) 8) := by
  obtain ⟨bal,nodes,links,opt⟩ := reduction i j k
  unfold nodeBound at nodes links
  exact ⟨bal,by omega,by omega,opt⟩

theorem dimension_reduced (h : Reduced i j k) :
    (indices i j k).length ≤ 840*(n+1) := by
  have b := (linear_reduction i j k).2.1
  have a := reduced_size i j k h
  unfold total at a
  omega

#print axioms linear_reduction

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
