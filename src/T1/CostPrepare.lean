import T1.Doubling
import T1.CostPrefix

/-! Build the shared power tables, compute all block labels and initial
positions, and charge the actual visits of the integer prefix loops. -/
namespace FinalT1.Cost
open Finset
noncomputable section
variable (s : Shop) (v : Bool)

/-- A table column is extended by one multiplication per level.
The previous columns remain stored. -/
def powers : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1,1,1,1,1)
  | j+1 =>
    let (a,b,c,d,f) := powers j
    (a*2,b*3,c*5,d*9,f*25)

theorem powers_eq (j : ℕ) : powers j = (2^j,3^j,5^j,9^j,25^j) := by
  induction j with
  | zero => simp [powers]
  | succ j ih => simp [powers,ih,pow_succ]

def stored (i : s.Op) := (selectLengths s v i).1

theorem stored_eq : stored s v = s.e v := by
  funext i
  rw [stored,selectLengths_spec]

def labels (j : ℕ) (i : s.Op) := (blockPass s (stored s v) j i).key
def basePos (i : s.Op) :=
  ∑ j ∈ range ((largest s).exponentFound+1), 3*(powers j).1 * labels s v j i

theorem label_spec (j : ℕ) (hj : j < s.q) (i : s.Op) :
    labels s v j i = s.k (s.e v) j i := by
  rw [labels,stored_eq]
  exact (blockPass_ok s (s.e v) hj i).1

theorem basePos_spec (i : s.Op) : basePos s v i = s.initial (s.e v) i := by
  rw [basePos,(lengthExecution s v).1,Shop.initial]
  exact sum_congr rfl fun j hj => by
    rw [label_spec s v j (mem_range.mp hj),powers_eq]

/-- For each (round, endpoint) scan the positive array to select its
prefix. Each selected record uses the integer charge numerator and
the comparison in readPrefix. The fixed fee includes writing the label
and adding its weighted contribution to the initial position. -/
def prefixCost :=
  ∑ j ∈ range s.q, (2 + ∑ i : s.Op, (12 + (∑ _k : s.Op, 10) +
    16*(blockPass s (stored s v) j i).visits))

theorem prefixBudget :
    prefixCost s v ≤ pass 12 10 6 8 ((s.N+1)*(s.N+1)*s.q) := by
  have h (j : ℕ) (hj : j ∈ range s.q) :
      2 + (∑ i : s.Op, (12 + (∑ _k : s.Op, 10) +
        16*(blockPass s (stored s v) j i).visits)) ≤ 38*((s.N+1)*(s.N+1)) := by
    have per (i : s.Op) (_ : i ∈ univ) :
        12 + (∑ _k : s.Op, 10) + 16*(blockPass s (stored s v) j i).visits ≤
          12 + s.N*10 + 16*s.N := by
      rw [sum_const,card_univ,smul_eq_mul]
      have := (blockPass_ok s (stored s v) (mem_range.mp hj) i).2.2.2
      have := s.ops_le
      omega
    have t := sum_le_sum per
    simp only [sum_const,card_univ,smul_eq_mul] at t ⊢
    have u := t.trans (Nat.mul_le_mul_right _ s.ops_le)
    nlinarith only [u,Nat.zero_le s.N,Nat.zero_le (s.N^2)]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul]
  unfold pass
  ring

theorem prefixExecution :
    (∀ j < s.q, ∀ i, (s.job i.val,labels s v j i) = s.block (s.e v) j i) ∧
    basePos s v = s.initial (s.e v) ∧
    prefixCost s v ≤ pass 12 10 6 8 ((s.N+1)*(s.N+1)*s.q) := by
  exact ⟨fun j hj i => Prod.ext rfl (label_spec s v j hj i),
    funext (basePos_spec s v),prefixBudget s v⟩

end
end FinalT1.Cost

