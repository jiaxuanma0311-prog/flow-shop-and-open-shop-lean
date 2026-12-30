import JointProgram
import CurrentCostOpenInput
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Sampling.Flexible
noncomputable section
set_option maxHeartbeats 600000
variable (C : ℕ → Net Port) (time : ℕ → ℕ)

def cnf (xs : List Clause) :=
  let u := Uniform.input xs
  let names := pool u.1 u.2.1 u.2.2
  Work.decide (format.runner C) (column names u.1) (column names u.2.1) (column names u.2.2)

def preparation (xs : List Clause) :=
  let u := Uniform.input xs
  let names := pool u.1 u.2.1 u.2.2
  5*xs.length+2 + names.length +
    (columnRun names u.1).2 + (columnRun names u.2.1).2 + (columnRun names u.2.2).2

theorem prep_bound (xs : List Clause) : preparation xs ≤ 100*(xs.length+1)^2 := by
  let u := Uniform.input xs
  let names := pool u.1 u.2.1 u.2.2
  have t := row_count xs
  have n : names.length = 3*(countRows xs+1) := pool_size _ _ _
  have lim : (countRows xs+1)*(names.length+2) ≤ 2*(xs.length+1)*(8*(xs.length+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have b : (countRows xs+1)*(names.length+2) ≤ 16*(xs.length+1)^2 :=
    lim.trans_eq (by ring)
  have l := col_cost names u.1
  have m := col_cost names u.2.1
  have r := col_cost names u.2.2
  have size : xs.length+1 ≤ (xs.length+1)^2 := Nat.le_self_pow (by decide) _
  change 5*xs.length+2 + names.length +
    (columnRun names u.1).2 + (columnRun names u.2.1).2 +
    (columnRun names u.2.2).2 ≤ _
  omega

/-- The search consumes dense variable numbers. The input clauses can
use arbitrary natural names and can contain zero to three literals. -/
def StandardCNF :=
  ∃ b e : ℕ, ∀ xs : List Clause,
    ((cnf C xs).out = true ↔ SAT xs) ∧
    preparation xs + Work.invoice (prices format time) (cnf C xs).visits ≤
      b*(xs.length+1)^e

theorem natural (h : Covered C time) : StandardCNF C time := by
  obtain ⟨e,b⟩ := h.2.2
  refine ⟨100+10^e,2+e,fun xs => ?_⟩
  let u := Uniform.input xs
  let names := pool u.1 u.2.1 u.2.2
  obtain ⟨dec,_,paid⟩ := b _ _ (column names u.1) (column names u.2.1) (column names u.2.2)
  refine ⟨dec.trans ((compact u.1 u.2.1 u.2.2).trans (input_ok xs)),?_⟩
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (prep_bound xs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · have small : width (countRows xs)+countRows xs+2 ≤ 10*(xs.length+1) := by
      have := row_count xs
      unfold width
      omega
    exact paid.trans ((Nat.pow_le_pow_left small e).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

end
end SharpFlow.Advice.Eliminate.Wiring
