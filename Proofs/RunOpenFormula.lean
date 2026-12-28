import RunOpenCNF
import RunOpenDecision

/-! Every original clause uses one auxiliary variable and two NAE
    clauses. Every variable of that intermediate formula then uses
    two positive names and one extra clause. Entries are accessed by
    index and use only a constant number of arithmetic operations. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work

variable (i j k : Cl n → Literal m)

def x₁ := entryMap (colA i) false
def x₂ := entryMap (colB j k) false
def x₃ (m n : Nat) := entryMap (colC m n) true

local notation "s₁" => x₁ i
local notation "s₂" => x₂ j k
local notation "s₃" => x₃ m n

theorem reduce : Sat s₁ s₂ s₃ ↔ Satisfiable i j k :=
  (remove_negations (colA i) (colB j k) (colC m n)).trans (encoded i j k)

theorem used_all : Reduced s₁ s₂ s₃ := no_unused _ _ _

theorem cnf_size :
    (indices s₁ s₂ s₃).length ≤ 840*(m+3*n+4) := by
  have h := dimension_reduced s₁ s₂ s₃ (used_all i j k)
  omega

def fromFormula := emit s₁ s₂ s₃
def dimensions (m n : Nat) := (2*(m+n+2),2*n+1+(m+n+2))

theorem cnf_output :
    (fromFormula i j k).1 = materialize (indices s₁ s₂ s₃) (makeSquare s₁ s₂ s₃) ∧
    (fromFormula i j k).2 ≤ budgetNodes (dimensions m n).1 (dimensions m n).2 :=
  emit_spec s₁ s₂ s₃

def decideCNF (solve : Dense → Timed Nat) : Timed Bool := classify s₁ s₂ s₃ solve

theorem integer_test {solve : Dense → Timed Nat} {a b c d : Nat}
    (ok : Approx solve a b) (strict : 3*a < 4*b)
    (fast : SolverBound solve c d) :
    ((decideCNF i j k solve).1 = true ↔ Satisfiable i j k) ∧
    (decideCNF i j k solve).2 ≤ costBound (dimensions m n).1 (dimensions m n).2 c d := by
  obtain ⟨h,cost⟩ := solver s₁ s₂ s₃ ok strict fast
  exact ⟨h.trans (reduce i j k),cost⟩

#print axioms integer_test

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
