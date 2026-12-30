import CurrentCostDims
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def charge (ω M : ℝ) (r c : ℕ) : ℝ :=
  let v : ℝ := max 1 c
  M*((r:ℝ)*v + v^(ω+2)*Real.log (2*v)^3)

/-- Deterministic external primitive with the contract of Li. Empty
    matrices are permitted and may be answered with zero charge. -/
structure Solver (ω M : ℝ) where
  call : ∀ (R C : Type) [Fintype R] [Fintype C], (R → C → ℝ) → (C → Bool) × ℕ
  bound : ∀ (R C : Type) [Fintype R] [Fintype C] (a : R → C → ℝ),
    (∀ j, ∑ i, (a i j)^2 ≤ 1) →
    let z := call R C a
    (∀ r, |∑ j, if z.1 j then a r j else -a r j| ≤ 99) ∧
    (z.2:ℝ) ≤ charge ω M (Fintype.card R) (Fintype.card C)

variable {ω M : ℝ} (o : Solver ω M) {I R C : Type}
  [Fintype I] [Fintype R] [DecidableEq R] [DecidableEq C]

def invoke (a : Layout I R C) :=
  o.call (↥(rows a)) (↥(cols a)) (fun r j => matrix a r.val j.val)

def sign (a : Layout I R C) (j : C) : Bool :=
  if hj : j ∈ cols a then (invoke o a).1 ⟨j,hj⟩ else false

theorem certified {a : Layout I R C} (h : Legal a) :
    Balanced a (sign o a) ∧ ((invoke o a).2:ℝ) ≤ charge ω M (rows a).card (cols a).card := by
  have e (j : ↥(cols a)) : ∑ r : ↥(rows a), (matrix a r.val j.val)^2 ≤ 1 := by
    rw [←sum_subtype (rows a) (fun _ => Iff.rfl) (fun r => (matrix a r j.val)^2)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (column_energy h _)
  have z := o.bound (↥(rows a)) (↥(cols a)) (fun r j => matrix a r.val j.val) e
  have cost := z.2
  rw [Fintype.card_coe,Fintype.card_coe] at cost
  refine ⟨?_,cost⟩
  let s := sign o a
  intro r
  by_cases hr : r ∈ rows a
  case neg =>
    have none (i) : r ∉ a.cells i := fun u => hr (mem_biUnion.mpr ⟨i,mem_univ _,u⟩)
    simp [none]
  have hs : |∑ j ∈ cols a, if s j then matrix a r j else -matrix a r j| ≤ 99 := by
    rw [sum_subtype _ (fun _ => Iff.rfl)]
    have eq (j : ↥(cols a)) : s j.val = (invoke o a).1 j := by
      simp only [s,sign,dif_pos j.property]
    simp_rw [eq]
    exact z.1 ⟨r,hr⟩
  have eq : (∑ j ∈ cols a, if s j then matrix a r j else -matrix a r j) =
      ∑ i, if r ∈ a.cells i then signed (value a) (fun k => s (a.col k)) i else 0 := by
    let f (j : C) (i : I) := if occurs a r j i then (if s j then value a i else -value a i) else 0
    have col (j : C) :
        (if s j then matrix a r j else -matrix a r j) = ∑ i, f j i := by
      cases t : s j
      · simp only [matrix,f,t,Bool.false_eq_true, if_false,←sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        split <;> simp
      · simp [matrix,f,t]
    simp_rw [col]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (a.col i) (show a.col i ∈ cols a from mem_image_of_mem _ (mem_univ i)) (by
      intro j _ ne
      exact if_neg (show ¬occurs a r j i from fun he => ne he.1.symm))]
    simp [f,occurs,signed]
  rw [eq] at hs
  exact hs



theorem execute (A : Rows I R C) (q : ℕ)
    (legal : ∀ j < q, ∀ y, Legal (A j y)) (x₀ : I → ℤ) :
    ∃ (x : ℕ → I → ℤ), x q = x₀ ∧
      Run q A x (fun j => sign o (A j (x (j+1)))) := by
  induction q generalizing x₀ with
  | zero =>
    exact ⟨fun _ => x₀,rfl,fun _ h => by omega⟩
  | succ n ih =>
    let y := shift x₀ (fun i => sign o (A n x₀) ((A n x₀).col i)) (2^n)
    obtain ⟨x,hx,hs⟩ := ih (fun j hj => legal j (by omega)) y
    refine ⟨fun i => if i = n+1 then x₀ else x i, by simp, ?_⟩
    intro j hj
    by_cases last : j = n
    · subst j
      simp only [if_pos, if_neg (show n ≠ n+1 by omega),hx]
      exact ⟨(certified o (legal n (by omega) x₀)).1, rfl⟩
    · simp only [if_neg (show j ≠ n+1 by omega),if_neg (show j+1 ≠ n+1 by omega)]
      exact hs j (by omega)

end
end CurrentUpper.Charged

