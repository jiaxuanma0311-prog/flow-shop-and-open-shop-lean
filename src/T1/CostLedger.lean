import T1.Base
import Mathlib.Tactic.IntervalCases

/-! Padded RAM trace. Visits count reads, arithmetic, comparisons and
writes. Include a loop counter and test. A null record supports empty
arrays. There is no loop over unlisted machines or jobs. -/
namespace FinalT1.Cost
open Finset
set_option maxHeartbeats 1000000

def pass (reads arith checks writes visits : ℕ) : ℕ :=
  (reads + arith + checks + writes + 2) * visits

/-- l = N+1. Nested scans for loads and minima per occurring job and
machine, then counts of long operations per occurring job. Double to
bracket m and construct the tables of powers and charges. Find each
nominal class by q threshold tests. At every level process the input
in route order, looking up the previous prefix for this job by a scan
of at most l entries. Update its scaled numerator, floor and initial
position. The threshold for L_r is scanned over the power table. -/
def prepare (l q : ℕ) :=
  pass 10 8 8 8 (l*l) +
  pass 8 4 6 4 (l*l) +
  pass 10 12 6 8 (q+8) +
  pass 8 6 6 4 (l*q) +
  pass 12 10 6 8 (l*l*q)

/-- Candidate keys for every (operation, depth), including null keys.
The bisections have q+8 comparisons. Pair comparisons mark duplicates
and identify each key's first occurrence. Prefix counts of unmarked
keys give dense indices. Initialize the active rectangle, scatter
entries using first-occurrence indices, shift and retain labels. -/
def iteration (l q r c : ℕ) :=
  pass 8 6 5 6 (l*q) +
  pass 4 4 3 3 (l*q*(q+8)) +
  pass 12 4 8 6 ((l*q)^2+l^2) +
  pass 4 4 4 4 (l*q+l) +
  pass 1 2 1 1 (r*c) +
  pass 8 8 4 6 (l*q) +
  pass 8 8 6 4 (l*(q+8))

/-- Compact the pairs (z,e) by first occurrence. For every batch
and every active machine scan the operations for the corresponding
load, and take a maximum. Sum preceding durations. Accumulate same
machine and batch predecessors in job order, then restore zero starts. -/
def output (l : ℕ) :=
  pass 8 4 6 5 (l*l) +
  pass 10 4 6 6 (l*l*l) +
  pass 8 4 6 4 (l*l) +
  pass 12 4 8 6 (l*l) +
  pass 8 4 5 4 (l*l)

def extra (s : Shop) (rows cols : Fin s.q → ℕ) :=
  prepare (s.N+1) s.q +
  (∑ j, iteration (s.N+1) s.q (rows j) (cols j)) +
  output (s.N+1)

theorem prepare_bound {l q : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q) :
    prepare l q ≤ 1024*l^2*q := by
  have a : 1 ≤ l^2 := one_le_pow₀ hl
  have b : l ≤ l^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hl
  have c : l^2 ≤ l^2*q := Nat.le_mul_of_pos_right _ hq
  have d := Nat.mul_le_mul_right q b
  have e := Nat.mul_le_mul_right q a
  unfold prepare pass
  nlinarith only [a,b,c,d,e]

theorem iteration_bound {l q r c : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q)
    (hr : r ≤ l*q) (hc : c ≤ l) :
    iteration l q r c ≤ 1024*(l*q)^2 := by
  have p : 1 ≤ l*q := Nat.mul_pos hl hq
  have a : l*q ≤ (l*q)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ p
  have b : l ≤ l*q := Nat.le_mul_of_pos_right _ hq
  have e : q ≤ l*q := Nat.le_mul_of_pos_left _ hl
  have d := Nat.pow_le_pow_left b 2
  have f := Nat.mul_le_mul_right (l*q) e
  have g := Nat.mul_le_mul hr (hc.trans b)
  unfold iteration pass
  nlinarith only [a,b,d,f,g,p]

theorem output_bound {l : ℕ} (hl : 1 ≤ l) : output l ≤ 1024*l^3 := by
  have a : l^2 ≤ l^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hl
  unfold output pass
  nlinarith only [a]

theorem extra_bound {s : Shop} {rows cols : Fin s.q → ℕ}
    (hr : ∀ i, rows i ≤ s.N*s.q) (hc : ∀ i, cols i ≤ s.N) :
    extra s rows cols ≤ 2048*((s.N+1)^2*s.q^3 + (s.N+1)^3) := by
  let l := s.N+1
  have hl : 1 ≤ l := by unfold l; omega
  have hq : 1 ≤ s.q := by unfold Shop.q; omega
  have b := sum_le_sum (s:=univ) (fun i _ =>
    iteration_bound hl hq ((hr i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      ((hc i).trans (Nat.le_succ _)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
  have a := prepare_bound hl hq
  have c := output_bound hl
  have dq : s.q ≤ s.q^3 := by simpa using Nat.pow_le_pow_right hq (by decide : 1 ≤ 3)
  have d := Nat.mul_le_mul_left (l^2) dq
  unfold extra
  change prepare l _ + (∑ j, iteration l _ (rows j) (cols j)) + output l ≤
    2048*(l^2*s.q^3+l^3)
  nlinarith only [a,b,c,d,Nat.zero_le (l^3)]

theorem cube (n : ℕ) : n^3 ≤ 8*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> norm_num
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [pow_succ 2]
    nlinarith [Nat.zero_le (z^3),Nat.zero_le (z^2)]

theorem pow_q (s : Shop) : 2^s.q ≤ 4*(s.n*s.m) := by
  have a : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ s.hn
  have b := s.hm
  unfold Shop.q
  cases he : Nat.clog 2 s.m with
  | zero => norm_num; omega
  | succ k =>
    have h : 2^k < s.m := by
      by_contra! h
      have := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp h
      omega
    rw [pow_add,pow_one,pow_succ]
    omega

theorem cube_q (s : Shop) : s.q^3 ≤ 32*(s.n*s.m) := by
  have := cube s.q
  have := pow_q s
  omega

theorem extra_cubic {s : Shop} {rows cols : Fin s.q → ℕ}
    (hr : ∀ i, rows i ≤ s.N*s.q) (hc : ∀ i, cols i ≤ s.N) :
    extra s rows cols ≤ 278528*(s.n*s.m)^3 := by
  have a : s.N+1 ≤ 2*(s.n*s.m) := by
    have := Nat.le_mul_of_pos_left s.m s.hn
    have := s.N_le
    have := s.hm
    omega
  refine (extra_bound hr hc).trans ?_
  refine (Nat.mul_le_mul_left 2048 (Nat.add_le_add
    (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) (cube_q s)) (Nat.pow_le_pow_left a 3))).trans_eq ?_
  ring

end FinalT1.Cost
