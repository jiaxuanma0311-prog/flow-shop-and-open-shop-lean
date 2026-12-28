import RunOpenMatrix
import RunOpenPromise

/-! The final interface is the emitted square list of lists. A solver
    sees only its consecutive integer indices. The underlying clause
    and star identifiers are not part of the promise or its answer. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


def rows {d : Nat} (Q : Array2 d) : Dense := List.ofFn (fun i => List.ofFn (Q i))

theorem rows_eq (xs : List Index) (A : Index → Index → Nat) :
    materialize xs A = rows (array xs A) := by
  unfold materialize
  rw [map_array]
  unfold rows array
  simp only [map_array]

variable (i j k : Cl n → Literal m)
local notation "s₁" => x₁ i
local notation "s₂" => x₂ j k
local notation "s₃" => x₃ m n

theorem output :
    ∃ (d : Nat) (Q : Array2 d),
      d = 831*m + 2457*n + 3288 ∧ FiniteBalanced Q ∧
      (fromFormula i j k).1 = rows Q ∧
      (fromFormula i j k).2 ≤ budgetNodes (dimensions m n).1 (dimensions m n).2 ∧
      (Satisfiable i j k → FiniteBest Q 6) ∧
      (¬ Satisfiable i j k → FiniteBest Q 8) := by
  obtain ⟨bal,_,eq,lim,yes,no⟩ := theorem4 i j k
  have dim := exact_dimension s₁ s₂ s₃
  refine ⟨_,array (indices s₁ s₂ s₃) (makeSquare s₁ s₂ s₃),by omega,finite_balanced bal,
    eq.trans (rows_eq _ _),lim,fun h => finite_best bal (yes h),fun h => finite_best bal (no h)⟩

def FiniteGap (judge : Dense → Timed Bool) (c d : Nat) :=
  ∀ (r : Nat) (Q : Array2 r), FiniteBalanced Q → (FiniteBest Q 6 ∨ FiniteBest Q 8) →
    let u := judge (rows Q)
    (FiniteBest Q 6 → u.1 = true) ∧ (FiniteBest Q 8 → u.1 = false) ∧
      u.2 ≤ c * (r+1)^d

theorem promise_solver {judge : Dense → Timed Bool} {c d : Nat} (ok : FiniteGap judge c d) :
    GapSolver judge c d := by
  intro xs A h best
  rw [rows_eq]
  obtain ⟨yes,no,cost⟩ := ok _ _ (finite_balanced h) (best.imp (finite_best h) (finite_best h))
  exact ⟨fun t => yes (finite_best h t),fun t => no (finite_best h t),cost⟩

def FiniteApprox (solve : Dense → Timed ℝ) (ρ : ℝ) (c d : Nat) :=
  ∀ (r : Nat) (Q : Array2 r), FiniteBalanced Q → (FiniteBest Q 6 ∨ FiniteBest Q 8) →
    let u := solve (rows Q)
    (∃ s, FiniteSchedule Q u.1 s) ∧ (∀ T, FiniteBest Q T → u.1 ≤ ρ*T) ∧
      u.2 ≤ c * (r+1)^d

noncomputable def threshold (solve : Dense → Timed ℝ) (xs : Dense) : Timed Bool :=
  let u := solve xs
  (decide (u.1 < 8),u.2+1)

theorem threshold_test {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (ok : FiniteApprox solve ρ c d) (strict : ρ < 4/3) :
    FiniteGap (threshold solve) (c+1) d := by
  intro r Q h promise
  obtain ⟨⟨s,hs⟩,bound,b⟩ := ok r Q h promise
  refine ⟨?_,?_,?_⟩
  · intro yes
    have a := bound 6 yes
    exact decide_eq_true (by linarith)
  · intro no
    have a := no.2 _ _ hs
    exact decide_eq_false (not_lt.mpr a)
  · have one : 1 ≤ (r+1)^d := Nat.pow_pos (Nat.succ_pos _)
    simp only [threshold,Nat.succ_mul]
    omega

theorem hardness {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (ok : FiniteApprox solve ρ c d) (strict : ρ < 4/3) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ i j k : Cl n → Literal m,
      ((runJudge (threshold solve) i j k).1 = true ↔ Satisfiable i j k) ∧
      (runJudge (threshold solve) i j k).2 ≤ A*(m+n+1)^B :=
  poly_promise (promise_solver (threshold_test ok strict))

#print axioms output
#print axioms hardness

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
