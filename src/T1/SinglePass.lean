import T1.CostWords
import T1.ScanInput
import Mathlib.Data.Finset.Sort

/-! One pass per level. The table stores rows indexed by (job,input
position). The predecessor query selects the last earlier row for that
job. Rows are written once. The reverse input list is traversed tail first. -/
namespace FinalT1.Cost
open Finset
variable (s : Shop) (v : Bool)

structure Sweep (s : Shop) where
  rows : s.Op → Acc
  steps : ℕ

def sweep (j : ℕ) : List s.Op → Sweep s
  | [] => ⟨fun _ => ⟨0,0,0⟩,2⟩
  | i :: tail =>
    let a := sweep j tail
    let old := if h : (s.before i).Nonempty then a.rows ((s.before i).max' h)
      else ⟨0,0,0⟩
    let fresh := bump s (stored s v) j i old
    ⟨fun t => if t = i then fresh else a.rows t,
     a.steps + (26 + 8 * Fintype.card s.Op)⟩

def routeList : List s.Op := univ.sort (· ≥ ·)

theorem sweep_correct (j : ℕ) (hj : j < s.q) (xs : List s.Op)
    (ordered : xs.Sorted (· > ·))
    (closed : ∀ i ∈ xs, ∀ t : s.Op, t < i → t ∈ xs) :
    ∀ i ∈ xs, (sweep s v j xs).rows i = blockPass s (stored s v) j i := by
  induction xs with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨high,rest⟩ := List.sorted_cons.mp ordered
    have down (a : s.Op) (ha : a ∈ tail) (b : s.Op) (lt : b < a) : b ∈ tail := by
      have p := closed a (List.mem_cons_of_mem i ha) b lt
      exact (List.mem_cons.mp p).resolve_left (ne_of_lt (lt.trans (high a ha)))
    have prev := ih rest down
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rw [sweep]
      simp only [if_true]
      rw [onePass s (stored s v) hj t]
      split
      next h =>
        have lt : (s.before t).max' h < t := (predecessor s t h).1
        have mem := closed t (List.mem_cons_self) _ lt
        rw [prev _ ((List.mem_cons.mp mem).resolve_left (ne_of_lt lt))]
      next => rfl
    · simp only [sweep,if_neg (ne_of_lt (high t ht))]
      exact prev t ht

theorem sweep_steps (j : ℕ) (xs : List s.Op) :
    (sweep s v j xs).steps = 2 + xs.length * (26+8*Fintype.card s.Op) := by
  induction xs with
  | nil => simp [sweep]
  | cons i tail ih => simp only [sweep,ih,List.length_cons,Nat.succ_mul,add_assoc]

def sweepLabels (j : ℕ) (i : s.Op) := ((sweep s v j (routeList s)).rows i).key
def sweepBill := ∑ j ∈ range s.q, (sweep s v j (routeList s)).steps

theorem sweep_eq (j : ℕ) (hj : j < s.q) : sweepLabels s v j = labels s v j := by
  have allMem (i : s.Op) : i ∈ routeList s := by simp [routeList]
  funext i
  exact congrArg Acc.key (sweep_correct s v j hj (routeList s) (sort_sorted_gt _)
    (fun _ _ _ _ => allMem _) i (allMem i))

/-- Per operation: eight accesses or tests for each candidate predecessor.
The fixed allowance includes updating the accumulator, writing its row
and the weighted contribution to the initial position. -/
theorem sweep_le : sweepBill s v ≤ prefixCost s v := by
  apply sum_le_sum
  intro j _
  rw [sweep_steps,routeList,length_sort,card_univ]
  apply Nat.add_le_add_left
  rw [←smul_eq_mul,←card_univ,←sum_const]
  apply sum_le_sum
  intro i _
  have pos : 1 ≤ (blockPass s (stored s v) j i).visits := by
    have nn : (source s i).Nonempty := ⟨i,mem_insert_self _ _⟩
    have aux (xs : List s.Op) : (readPrefix s (stored s v) j xs).visits = xs.length := by
      induction xs with
      | nil => rfl
      | cons t ts ih => simp [readPrefix,ih]
    rw [blockPass,aux,length_toList]
    exact card_pos.mpr nn
  rw [sum_const,card_univ,smul_eq_mul]
  omega

theorem singlePass :
    (∀ j < s.q, sweepLabels s v j = labels s v j) ∧
    sweepBill s v ≤ pass 12 10 6 8 ((s.N+1)*(s.N+1)*s.q) ∧
    loadBill s + lengthCost s v + 20*(s.q+8) + sweepBill s v ≤ inputCost s v :=
  ⟨sweep_eq s v,(sweep_le s v).trans (prefixBudget s v),
    Nat.add_le_add_left (sweep_le s v) _⟩
end FinalT1.Cost

namespace FinalT1.Cost
open Finset
variable (s : Shop) (v : Bool)

/-- The traversal is already present in the positive input array.
Use its reverse indexing, with no sorting pass. -/
theorem routeList_eq : routeList s = (records s).reverse := by
  have only (i : Fin s.N) (x : s.Op) (hx : x ∈ positiveRecord s i) : i = x.val := by
    unfold positiveRecord at hx
    split at hx
    next h => simpa using congrArg Subtype.val (Option.mem_some_iff.mp hx)
    next => contradiction
  have ord : (records s).reverse.Sorted (· > ·) := by
    apply List.pairwise_reverse.mpr
    apply List.Pairwise.filterMap (positiveRecord s) _ (List.pairwise_lt_finRange s.N)
    intro i k lt a ha b hb
    rw [only i a ha,only k b hb] at lt
    exact lt
  apply List.Sorted.eq_of_mem_iff (sort_sorted_gt _) ord
  intro i
  have m : i ∈ records s := List.mem_toFinset.mp (by rw [records_all]; exact mem_univ _)
  simp [m]

theorem sweep_initial (i : s.Op) :
    (∑ j ∈ range s.q, 3*(powers j).1 * sweepLabels s v j i) = s.initial (s.e v) i := by
  rw [← basePos_spec s v i,basePos,(lengthExecution s v).1]
  exact sum_congr rfl fun j hj => by rw [sweep_eq s v j (mem_range.mp hj)]

end FinalT1.Cost
