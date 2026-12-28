import RunOpenPolynomial
import RunOpenRealDecision

/-! The promise test is only applied when the optimum is six or
    eight. The SAT decider and the scheduler use the very same array.
    Bounds on an external solver are conditional on its stated charge. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


def GapSolver (judge : Dense → Timed Bool) (c d : Nat) :=
  ∀ xs A, Balanced xs A → (RealBest A 6 ∨ RealBest A 8) →
    let u := judge (materialize xs A)
    (RealBest A 6 → u.1 = true) ∧ (RealBest A 8 → u.1 = false) ∧
      u.2 ≤ c * (xs.length+1)^d

def runJudge (judge : Dense → Timed Bool) (i j k : Cl n → Literal m) : Timed Bool :=
  let input := fromFormula i j k
  let out := judge input.1
  (out.1,input.2+out.2+1)

theorem promise_test {judge : Dense → Timed Bool} {c d : Nat}
    (ok : GapSolver judge c d) (i j k : Cl n → Literal m) :
    ((runJudge judge i j k).1 = true ↔ Satisfiable i j k) ∧
    (runJudge judge i j k).2 ≤ costBound (dimensions m n).1 (dimensions m n).2 c d := by
  let xs := indices (x₁ i) (x₂ j k) (x₃ m n)
  let A := makeSquare (x₁ i) (x₂ j k) (x₃ m n)
  obtain ⟨bal,_,eq,cost,yes,no⟩ := theorem4 i j k
  have promised : RealBest A 6 ∨ RealBest A 8 := by
    by_cases h : Satisfiable i j k
    · exact Or.inl (yes h)
    · exact Or.inr (no h)
  obtain ⟨left,right,b⟩ := ok xs A bal promised
  constructor
  · simp only [runJudge,eq]
    refine ⟨?_,fun h => left (yes h)⟩
    intro h
    by_contra miss
    exact Bool.noConfusion (h.symm.trans (right (no miss)))
  · have size := Nat.add_le_add_right (indices_size (x₁ i) (x₂ j k) (x₃ m n)).2 1
    have call := Nat.le_trans b (Nat.mul_le_mul_left c (Nat.pow_le_pow_left size d))
    change (judge (materialize _ _)).2 ≤ _ at call
    change (fromFormula i j k).1 = materialize xs A at eq
    rw [←eq] at call
    exact Nat.add_le_add_right (Nat.add_le_add cost call) 1

theorem poly_promise {judge : Dense → Timed Bool} {c d : Nat}
    (ok : GapSolver judge c d) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ i j k : Cl n → Literal m,
      ((runJudge judge i j k).1 = true ↔ Satisfiable i j k) ∧
      (runJudge judge i j k).2 ≤ A*(m+n+1)^B := by
  obtain ⟨A,B,h⟩ := poly_cnf c d
  refine ⟨A,B,?_⟩
  intro m n i j k
  obtain ⟨ans,le⟩ := promise_test ok i j k
  exact ⟨ans,Nat.le_trans le (h m n)⟩

theorem poly_real_test {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (alg : RealApprox solve ρ c d) (strict : ρ < 4/3) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ i j k : Cl n → Literal m,
      ((realTest i j k solve).1 = true ↔ Satisfiable i j k) ∧
      (realTest i j k solve).2 ≤ A*(m+n+1)^B := by
  obtain ⟨A,B,h⟩ := poly_cnf c d
  refine ⟨A,B,?_⟩
  intro m n i j k
  obtain ⟨ans,le⟩ := real_test i j k alg strict
  exact ⟨ans,Nat.le_trans le (h m n)⟩

#print axioms poly_promise
#print axioms poly_real_test

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
