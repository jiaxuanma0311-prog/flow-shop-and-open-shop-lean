import RunOpenConclusion

/-! The formulation with the paper's starting problem: a nonempty
    monotone NAE formula, allowing repeated variables. The bound in
    the number of clauses uses the deletion of unused variables. -/

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


theorem relax_deadline {d : Nat} {Q : Array2 d} {T D : ℝ} {s}
    (hs : FiniteSchedule Q T s) (h : T ≤ D) : FiniteSchedule Q D s :=
  ⟨hs.nonnegative,fun i j p => le_trans (hs.finish i j p) h,hs.separate⟩

theorem feasible_iff {d : Nat} {Q : Array2 d} {T : ℝ}
    (h : FiniteBest Q T) (D : ℝ) : (∃ s, FiniteSchedule Q D s) ↔ T ≤ D := by
  obtain ⟨⟨s,ok⟩,opt⟩ := h
  exact ⟨fun ⟨t,u⟩ => opt D t u,fun le => ⟨s,relax_deadline ok le⟩⟩

def nonzeros (a : List Nat) := (a.filter (fun x => decide (0 < x))).length

theorem entries_bound {d : Nat} {Q : Array2 d} (bal : FiniteBalanced Q) :
    ((rows Q).map nonzeros).sum ≤ 4*d := by
  have aux (xs : Dense) (small : ∀ x ∈ xs, nonzeros x ≤ 4) :
      (xs.map nonzeros).sum ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := small x (by simp)
      have tail := ih (fun y u => small y (by simp [u]))
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have a (x : List Nat) (mem : x ∈ rows Q) : nonzeros x ≤ 4 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact (bal.loads i false).2
  simpa only [rows,List.length_ofFn] using aux (rows Q) a

theorem monotone_output (i j k : Cl n → Var m) (used : Reduced i j k) :
    ∃ (d : Nat) (Q : Array2 d),
      d = 9*m + 813*(n+1) ∧ d ≤ 840*(n+1) ∧ FiniteBalanced Q ∧
      (emit i j k).1 = rows Q ∧ (emit i j k).2 ≤ budgetNodes m n ∧
      ((rows Q).map nonzeros).sum ≤ 3360*(n+1) ∧
      (Sat i j k → FiniteBest Q 6) ∧ (¬ Sat i j k → FiniteBest Q 8) ∧
      (∀ D : ℝ, (∃ s, FiniteSchedule Q D s) ↔ 6 ≤ D ∧ (Sat i j k ∨ 8 ≤ D)) := by
  obtain ⟨bal,b,yes,no⟩ := real_linear i j k used
  obtain ⟨eq,cost⟩ := emit_spec i j k
  have a := finite_balanced bal
  have c := entries_bound a
  refine ⟨_,_,exact_dimension i j k,b,a,eq.trans (rows_eq _ _),cost,by omega,
    fun h => finite_best bal (yes h),fun h => finite_best bal (no h),?_⟩
  intro D
  by_cases h : Sat i j k
  · rw [feasible_iff (finite_best bal (yes h))]
    simp only [h,true_or,and_true]
  · rw [feasible_iff (finite_best bal (no h))]
    simp only [h,false_or]
    exact ⟨fun u => ⟨by linarith,u⟩,fun u => u.2⟩

theorem signed_output (i j k : Cl n → Literal m) :
    ∃ (d : Nat) (Q : Array2 d),
      d = 831*m + 813*(n+1) ∧ FiniteBalanced Q ∧
      (emit (entryMap i false) (entryMap j false) (entryMap k true)).1 = rows Q ∧
      (emit (entryMap i false) (entryMap j false) (entryMap k true)).2 ≤ budgetNodes (2*m) (n+m) ∧
      (signed i j k → FiniteBest Q 6) ∧ (¬ signed i j k → FiniteBest Q 8) := by
  obtain ⟨d,Q,sz,_,bal,out,b,_,yes,no,_⟩ := monotone_output _ _ _ (no_unused i j k)
  exact ⟨d,Q,by omega,bal,out,b,fun u => yes ((remove_negations i j k).mpr u),
    fun h => no (fun u => h ((remove_negations i j k).mp u))⟩

#print axioms monotone_output
#print axioms signed_output

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
