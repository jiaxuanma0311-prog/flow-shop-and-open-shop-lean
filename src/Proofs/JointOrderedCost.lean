import JointOrdered
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
open Sampling.Flexible.Tagged CheckWork

/-- The cost of resolving a wire in a prefix of depth d includes the
previous renamings. At most three new names appear at each depth. -/
def copyCost (d : ℕ) := 3*d+1

/-- Two operand lookups, at most three gate records, then a single
lookup of the output after the final row. -/
def visits (d : ℕ) : List Entry → ℕ
  | [] => copyCost d
  | h :: t => 2 * copyCost d + h.op.width + visits (d+1) t

theorem visits_cover (t : List Entry) (d : ℕ) :
    (t.map (fun h => h.op.width)).sum + 1 ≤ visits d t := by
  induction t generalizing d with
  | nil => simp [visits,copyCost]
  | cons h t ih =>
    have := ih (d+1)
    simp only [List.map_cons,List.sum_cons,visits]
    omega

theorem visits_bound (t : List Entry) (d : ℕ) :
    visits d t ≤ (t.length+1) * (6*(d+t.length)+5) := by
  induction t generalizing d with
  | nil => simp [visits,copyCost]; omega
  | cons h t ih =>
    have e : h.op.width ≤ 3 := by cases h.op <;> decide
    have a := ih (d+1)
    rw [show d+1+t.length=d+(t.length+1) by omega] at a
    rw [visits,List.length_cons,Nat.add_mul (t.length+1),one_mul,copyCost]
    omega

def emit (gen : ℕ → Table × ℕ) (n : ℕ) : Net Port × ℕ :=
  let (T,time) := gen n
  (T.net,time + visits 0 T.rows)

theorem write (gen : ℕ → Table × ℕ) (n : ℕ) :
    (emit gen n).1.size + 1 ≤ (emit gen n).2 := by
  simp only [emit,Table.net,count]
  exact (visits_cover _ _).trans (Nat.le_add_left _ _)

theorem fast {gen : ℕ → Table × ℕ}
    (output : ∀ n, (gen n).1.rows.length ≤ (gen n).2)
    (cost : Small (fun n => (gen n).2)) :
    Small (fun n => (emit gen n).2) := by
  have small : Small (fun n => (gen n).1.rows.length) := cost.mono output
  apply (cost.add ((small.add (Small.const 1)).mul
    (((Small.const 6).mul small).add (Small.const 5)))).mono
  intro n
  apply Nat.add_le_add_left
  simpa using visits_bound (gen n).1.rows 0

theorem correct {gen : ℕ → Table × ℕ} {f : Bits → Bool}
    (sem : ∀ x : Bits, (gen x.length).1.eval x = f x) :
    Evaluates (fun n => (emit gen n).1) f := by
  intro x
  exact (run _ _ first _).trans (sem x)

end SharpFlow.Advice.Eliminate.Wiring.Ordered
