import T1.Output
import T1.Horizon
import T1.CostLedger
import T1.Run

namespace FinalT1.Output
open Finset Run

/-- The five summands charge the flag table, duration table, offsets
    together with total time, positive starts and restored starts. -/
def count (n N : ℕ) :=
  (1+n*(1+n*15+3)) +
  (1+n*(1+n*(1+n*18+5)+3)) +
  ((1+n*(1+n*20+3)) + (1+n*8)) +
  (1+n*(2+(1+n*22)+3)) +
  (1+N*(1+n*14+3+3))

variable (s : Shop) (e z : s.Op → ℕ)
set_option maxHeartbeats 800000 in
theorem execute_count : (execute s e z).cost = count (Fintype.card s.Op) s.N := by
  simp only [execute,heads,lengths,offsets,total,begins,restore,last,before,machine,same,
    tabulate,testAll,sumTable,maxTable,gate,both,either,Run.eq,Run.lt,Run.add,rd,pair,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,count]
  ring

theorem count_le {n N : ℕ} (h : n ≤ N) : count n N ≤ Cost.output (N+1) := by
  have same : count n N ≤ count N N := by
    unfold count
    gcongr
  apply same.trans
  unfold count Cost.output Cost.pass
  nlinarith only [Nat.zero_le N,Nat.zero_le (N^2),Nat.zero_le (N^3)]

theorem execute_le : (execute s e z).cost ≤ Cost.output (s.N+1) :=
  (execute_count s e z).trans_le (count_le s.ops_le)

/-- Direct connection to both rounding variants of the deterministic run. -/
theorem output (v : Bool) (li : Li) :
    let result := execute s (s.e v) (s.z v li)
    result.val = (s.start (s.e v) (s.z v li),s.span (s.e v) (s.z v li)) ∧
    result.cost ≤ Cost.output (s.N+1) :=
  ⟨execute_eq s _ _ (s.route v li),execute_le s _ _⟩

/-- The stored integer horizon is the actual makespan, including empty inputs. -/
theorem actual (v : Bool) (li : Li) :
    let result := execute s (s.e v) (s.z v li)
    univ.sup (fun i => result.val.1 i + s.p i) = result.val.2 ∧
    s.Feasible (fun i => (result.val.1 i : ℝ)) result.val.2 ∧
    result.cost ≤ Cost.output (s.N+1) := by
  have h := output s v li
  dsimp only at h ⊢
  rw [h.1]
  exact ⟨s.makespan_eq _ _ (s.route v li),s.integral _ _ (s.route v li),h.2⟩

end FinalT1.Output

