import JointPrime
namespace SharpFlow.Advice.Eliminate.Prime
namespace Search

/-- Try all possible divisors 2,...,k+1. Record a constant charge for
each loop step, including the remainder, comparison and conjunction. -/
def sieve (n : ℕ) : ℕ → Bool × ℕ
  | 0 => (true,1)
  | k+1 =>
    let old := sieve n k
    (old.1 && decide (n % (k+2) ≠ 0), old.2+6)

theorem sieve_exact (n k : ℕ) :
    ((sieve n k).1 = true ↔ ∀ m, 2 ≤ m → m < k+2 → ¬ m ∣ n) ∧
    (sieve n k).2 = 6*k+1 := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    simp only [sieve,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2,←Nat.dvd_iff_mod_eq_zero]
    refine ⟨⟨?_,?_⟩,by omega⟩
    · rintro ⟨h,hk⟩ m hm mb
      rcases Nat.eq_or_lt_of_le (show m ≤ k+2 by omega) with e|e
      · subst m; exact fun hd => hk (Nat.dvd_iff_mod_eq_zero.mp hd)
      exact h m hm e
    exact fun h => ⟨fun m hm mb => h m hm (by omega),fun d => h (k+2) (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr d)⟩

def test (n : ℕ) : Bool × ℕ :=
  let r := sieve n (n-2)
  (decide (2 ≤ n) && r.1,r.2+3)

theorem test_exact (n : ℕ) :
    ((test n).1 = true ↔ Nat.Prime n) ∧ (test n).2 ≤ 6*n+4 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,(sieve_exact n (n-2)).1,
    (sieve_exact n (n-2)).2,Nat.prime_def_lt']
  refine ⟨?_,by omega⟩
  by_cases h : 2 ≤ n
  · rw [Nat.sub_add_cancel h]
  simp [h]

/-- Search a bounded interval from left to right. Retain the
first prime found. Zero denotes failure. -/
def scan (lo : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 =>
    let old := scan lo k
    let t := test k
    (if lo ≤ k ∧ t.1 = true ∧ old.1 = 0 then k else old.1,old.2+t.2+9)

theorem scan_exact (lo k : ℕ) :
    ((scan lo k).1 = 0 ↔ ¬ ∃ p, lo ≤ p ∧ p < k ∧ Nat.Prime p) ∧
    ((scan lo k).1 ≠ 0 →
      lo ≤ (scan lo k).1 ∧ (scan lo k).1 < k ∧ Nat.Prime (scan lo k).1 ∧
      ∀ p, lo ≤ p → p < k → Nat.Prime p → (scan lo k).1 ≤ p) ∧
    (scan lo k).2 ≤ (6*k+13)*k+1 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    simp only [scan,(test_exact k).1]
    refine ⟨?_,?_,by nlinarith [(test_exact k).2,ih.2.2]⟩
    · split
      · next h => simp [h.2.1.ne_zero]; exact ⟨k,h.1,by omega,h.2.1⟩
      · next h =>
        constructor
        · rintro e ⟨p,l,u,pr⟩
          by_cases b : p = k
          · subst p; exact h ⟨l,pr,e⟩
          exact ih.1.mp e ⟨p,l,by omega,pr⟩
        exact fun h' => ih.1.mpr (fun ⟨p,l,u,pr⟩ => h' ⟨p,l,by omega,pr⟩)
    · split
      · next h =>
        exact fun _ => ⟨h.1,by omega,h.2.1,fun p l _ pr =>
          le_of_not_gt fun bad => ih.1.mp h.2.2 ⟨p,l,bad,pr⟩⟩
      · intro ok
        obtain ⟨l,u,pr,first⟩ := ih.2.1 ok
        refine ⟨l,by omega,pr,fun p lp up pp => ?_⟩
        by_cases b : p < k
        · exact first p lp b pp
        omega

end Search
end SharpFlow.Advice.Eliminate.Prime
