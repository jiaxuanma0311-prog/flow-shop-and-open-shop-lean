import RouteMaps

namespace SharpFlow.Elimination
variable {A K : Type} [Field K] [DecidableEq K]

/-- A column index together with a row having a pivot there. -/
abbrev Pivot (A K : Type) := A × (A → K)

/-- Eliminate the pivot coordinate from a dense row. -/
def clear (p : Pivot A K) : (A → K) →ₗ[K] (A → K) where
  toFun x := x - (x p.1 / p.2 p.1) • p.2
  map_add' := by
    intro x y
    simp only [Pi.add_apply,add_div,add_smul]
    abel
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc,smul_sub,smul_smul]

/-- Pivots are stored in reverse order. -/
def run : List (Pivot A K) → (A → K) →ₗ[K] (A → K)
  | [] => LinearMap.id
  | p::ps => (clear p).comp (run ps)

/-- Process an equation once. A redundant equation produces no pivot. -/
def compile (cs : List A) : List (A → K) → List (Pivot A K)
  | [] => []
  | r::rs =>
    let ps := compile cs rs
    let y := run ps r
    match cs.find? (fun i => decide (y i ≠ 0)) with
    | none => ps
    | some i => (i,y)::ps

variable (cs : List A)

theorem pivot_count (rows : List (A → K)) :
    (compile cs rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [compile]
  | cons r rs ih =>
    simp only [compile,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem annihilate (all : ∀ i, i ∈ cs) (rows : List (A → K)) :
    ∀ r ∈ rows, run (compile cs rows) r = 0 := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    intro x hx
    let y := run (compile cs rs) r
    have recEq : compile cs (r::rs) =
        match cs.find? (fun i => decide (y i ≠ 0)) with
        | none => compile cs rs
        | some i => (i,y)::compile cs rs := by rw [compile]
    rw [recEq]
    split
    · rename_i h
      rcases List.mem_cons.mp hx with e|e
      · subst x
        funext i
        have z := List.find?_eq_none.mp h i (all i)
        simpa [y] using z
      exact ih _ e
    · rename_i i h
      rw [run,LinearMap.comp_apply]
      rcases List.mem_cons.mp hx with e|e
      · subst x
        have nz : y i ≠ 0 := by simpa using (List.find?_some h)
        change y - (y i/y i) • y = 0
        rw [div_self nz,one_smul,sub_self]
      rw [ih _ e,map_zero]

theorem removed (W : Submodule K (A → K)) (rows : List (A → K))
    (h : ∀ r ∈ rows, r ∈ W) (x : A → K) :
    x - run (compile cs rows) x ∈ W := by
  induction rows generalizing x with
  | nil => simp [compile,run]
  | cons r rs ih =>
    have recIn := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have yr := W.sub_mem (h r (List.mem_cons_self ..)) (recIn r)
    rw [sub_sub_cancel] at yr
    simp only [compile]
    split
    · exact recIn x
    · rename_i i _
      let R := run (compile cs rs)
      change x - (R x - (R x i / R r i) • R r) ∈ W
      rw [sub_sub_eq_add_sub,add_sub_right_comm]
      exact W.add_mem (recIn x) (W.smul_mem _ yr)

def project (W : Submodule K (A → K)) (rows : List (A → K))
    (h : ∀ r ∈ rows, r ∈ W) : (A → K) →ₗ[K] W :=
  (LinearMap.id - run (compile cs rows)).codRestrict W (removed cs W rows h)

theorem onto (all : ∀ i, i ∈ cs) (rows : List (A → K)) (W : Submodule K (A → K))
    (h : ∀ r ∈ rows, r ∈ W) (s : W ≤ Submodule.span K {r | r ∈ rows}) :
    Function.Surjective (project cs W rows h) := by
  have vanish : Submodule.span K {r | r ∈ rows} ≤ LinearMap.ker (run (compile cs rows)) :=
    Submodule.span_le.mpr fun r hr => LinearMap.mem_ker.mpr (annihilate cs all rows r hr)
  intro w
  refine ⟨w.val, Subtype.ext ?_⟩
  change w.val - run (compile cs rows) w.val = w.val
  rw [LinearMap.mem_ker.mp (vanish (s w.property)),sub_zero]

end SharpFlow.Elimination
