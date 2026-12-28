import JointQuery
import Mathlib.NumberTheory.Bertrand
namespace SharpFlow.Advice.Eliminate.Prime
def bits (q : ℕ) := (q-1).log2+1

theorem interval (q : ℕ) : ∃ p, Nat.Prime p ∧ bits q ≤ p ∧ p ≤ 2*bits q := by
  obtain ⟨p,h,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul (bits q) (by unfold bits; omega)
  exact ⟨p,h,a.le,b⟩
def pick (q : ℕ) := Nat.find (interval q)
def row (q : ℕ) := pick q - 2
def slots (q : ℕ) := 2*bits q

theorem bounds (q : ℕ) : Nat.Prime (pick q) ∧ bits q ≤ pick q ∧ pick q ≤ slots q :=
  Nat.find_spec (interval q)
theorem first (q p : ℕ) (prime : Nat.Prime p) (ge : bits q ≤ p) : pick q ≤ p := by
  by_cases h : p ≤ slots q
  · exact Nat.find_min' (interval q) ⟨prime,ge,h⟩
  exact (bounds q).2.2.trans (le_of_not_ge h)
theorem label (q : ℕ) : row q+2 = pick q := Nat.sub_add_cancel (bounds q).1.two_le

theorem upper {q r : ℕ} (hq : q ≤ 2^r) (pos : 0 < r) : bits q ≤ r := by
  unfold bits
  rcases Nat.eq_zero_or_pos q with e|e
  · simp [e]; exact pos
  by_cases h : q = 1
  · simp [h]; exact pos
  exact (Nat.log2_lt (by omega : q-1 ≠ 0)).mpr (by omega)

theorem lower (q : ℕ) : q ≤ 2^bits q := by
  have h := Nat.lt_log2_self (n:=q-1)
  unfold bits
  omega

theorem fits (m q : ℕ) (le : q ≤ m) : row q < slots m := by
  have h := upper (le.trans (lower m)) (by unfold bits; omega)
  have t := (bounds q).2.2
  have e := label q
  unfold slots at *
  omega

theorem slot_budget (r q : ℕ) (le : q ≤ 2^r) : slots q ≤ (r+2)^2 := by
  have s := upper (le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r))) (by omega)
  unfold slots; nlinarith

theorem elementary (n : ℕ) (h : 3 ≤ n) : 2*(n+1) ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

theorem scale {q M : ℕ} (large : 2^(M+4) < q) :
    Nat.Prime (row q+2) ∧ M ≤ row q+2 ∧ row q+2 ≤ q ∧ q ≤ 2^(row q+2) := by
  rw [label]
  obtain ⟨ok,lo,hi⟩ := bounds q
  have size : M+4 < bits q := by
    by_contra! u
    exact (not_le.mpr large) ((lower q).trans (Nat.pow_le_pow_right (by decide) u))
  have e := Nat.log2_self_le (n:=q-1) (by have p := Nat.one_le_pow (M+4) 2 (by decide); omega)
  refine ⟨ok,by omega,hi.trans ?_,(lower q).trans (Nat.pow_le_pow_right (by decide) lo)⟩
  unfold slots bits at *
  exact (elementary _ (by omega)).trans (by omega)
end SharpFlow.Advice.Eliminate.Prime
