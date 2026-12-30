import JointInvoiceEmit

namespace SharpFlow.Advice.Eliminate.SearchPoly
open Prime.Search

/-- Build the entire list of divisors tested by the original bounded sieve.
The test at position i uses i+2. -/
def badDiv (n k : ℕ) :=
  (List.range k).filter (fun i => decide (n % (i+2) = 0))

theorem sieve_failed (n k : ℕ) :
    decide ((badDiv n k).length = 0) = (sieve n k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sieve, ← ih]
    by_cases h : n % (k+2) = 0
    · simp [badDiv, List.range_succ, List.filter_append, h]
    · simp [badDiv, List.range_succ, List.filter_append, h]

def candidates (lo k : ℕ) :=
  (List.range k).filter (fun i => decide (lo ≤ i) && (test i).1)

/-- A zero sentinel cannot occur in the filtered list, including at lo=0. -/
theorem first_candidate (lo k : ℕ) :
    (candidates lo k)[0]?.getD 0 = (scan lo k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have append : candidates lo (k+1) = candidates lo k ++
        (if lo ≤ k ∧ (test k).1 = true then [k] else []) := by
      simp only [candidates, List.range_succ, List.filter_append, List.filter_cons,
        List.filter_nil, Bool.and_eq_true, decide_eq_true_eq]
    rw [scan, append, ← ih]
    cases h : candidates lo k with
    | nil =>
      simp only [List.nil_append, List.getElem?_nil, Option.getD_none, and_true]
      split <;> rfl
    | cons a as =>
      have mem : a ∈ candidates lo k := h.symm ▸ List.mem_cons_self ..
      simp only [candidates, List.mem_filter, Bool.and_eq_true] at mem
      have prime := (test_exact a).1.mp mem.2.2
      simp [prime.ne_zero]

theorem scan_cost (lo k : ℕ) :
    1 + ((List.range k).map (fun i => 6 * (i-2) + 1 + 3 + 9)).sum = (scan lo k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan, List.range_succ, List.map_append, List.sum_append]
    simp only [test, (sieve_exact k (k-2)).2, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

end SharpFlow.Advice.Eliminate.SearchPoly
