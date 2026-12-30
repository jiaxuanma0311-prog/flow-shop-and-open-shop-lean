import OpenBuild

namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding

/- A finite instance uses the same list of indices on both axes.
   The function is extended by zero off the listed rows and columns. -/
structure Balanced (xs : List Index) (A : Index → Index → Nat) : Prop where
  distinct : xs.Nodup
  positive_size : 0 < xs.length
  support : ∀ x y, 0 < A x y → x ∈ xs ∧ y ∈ xs
  entry : ∀ x y, A x y ≤ 4
  rows_columns : ∀ x ∈ xs, ∀ axis,
    (xs.map (scan A axis x)).sum = 6 ∧
    (xs.filter (fun y => decide (0 < scan A axis x y))).length ≤ 4

def Best (A : Index → Index → Nat) (t : Nat) : Prop :=
  (∃ s, Scheduled A t s) ∧ ∀ T s, Scheduled A T s → t ≤ T

variable {m n : Nat} (i j k : Cl n → Var m)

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

theorem positive_dimension : 0 < (indices m n).length := by
  let c : Cl n := ⟨0,by omega⟩
  let u : Index := ((side (Node.clause (m:=m) c), number (Node.clause (m:=m) c)),0)
  have a : u ∈ indices m n := by
    rw [indices,(distinct_spec _).2.2,List.mem_flatMap]
    exact ⟨.clause c,nodes_spec.mpr (by simp [live]),List.mem_map.mpr ⟨0,mem_allFin _,rfl⟩⟩
  exact List.length_pos_of_mem a

theorem balanced : Balanced (indices m n) (makeSquare i j k) := by
  rw [makeSquare_eq]
  exact ⟨(indices_size m n).1,positive_dimension,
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
    Balanced (indices m n) (makeSquare i j k) ∧
    (indices m n).length ≤ 3 * nodeBound m n ∧
    (arrows i j k).length ≤ 4 * nodeBound m n ∧
    (Sat i j k → Best (makeSquare i j k) 6) ∧
    (¬ Sat i j k → Best (makeSquare i j k) 8) :=
  ⟨balanced i j k,(indices_size m n).2,arrows_size i j k,built_optimum i j k⟩

end FlowShop.OpenShop.Global.Assembly.Construction
