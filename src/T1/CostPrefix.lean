import T1.CostInput
import T1.Prefix

/-! Integer implementation of prefix blocks. The common denominator
is independent of the number of additions and the processing times. -/
namespace FinalT1.Cost
open Finset
variable (s : Shop) (e : s.Op → ℕ)

def den : ℕ := 25^s.q
def num (j : ℕ) (i : s.Op) :=
  if e i ≤ j then (j-e i+1) * 9^(j-e i) * 25^(s.q-(j-e i)) else 0

theorem den_pos : 0 < den s := by unfold den; positivity

theorem num_eq {j : ℕ} (hj : j < s.q) (i : s.Op) :
    (num s e j i : ℝ) = s.w e j i * den s := by
  unfold num Shop.w atScale chargeWeight den
  split
  next h =>
    push_cast
    let d := j - e i
    have rem : (25:ℝ)^s.q = 25^d * 25^(s.q-d) := by
      rw [← pow_add, Nat.add_sub_of_le (show d ≤ s.q by unfold d; omega)]
    have p : ((3/5:ℝ)^d)^2 * 25^d = (9:ℝ)^d := by
      rw [← pow_mul,mul_comm d 2,pow_mul,← mul_pow]
      norm_num
    rw [rem,← p]
    ring
  next => simp

theorem num_le {j : ℕ} (hj : j < s.q) (i : s.Op) :
    num s e j i ≤ den s := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [num_eq s e hj]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (s.w_bound e _ _).2

structure Acc where
  total : ℕ
  key : ℕ
  visits : ℕ

def readPrefix (j : ℕ) : List s.Op → Acc
  | [] => ⟨0,0,0⟩
  | i::is =>
      let a := readPrefix j is
      let u := a.total + num s e j i
      let k := if (a.key+1)*den s ≤ u then a.key+1 else a.key
      ⟨u,k,a.visits+1⟩

theorem readPrefix_ok {j : ℕ} (hj : j < s.q) (is : List s.Op) :
    let a := readPrefix s e j is
    a.total = (is.map (num s e j)).sum ∧
    a.key * den s ≤ a.total ∧ a.total < (a.key+1)*den s ∧
    a.total ≤ is.length * den s ∧ a.key ≤ is.length ∧ a.visits = is.length := by
  induction is with
  | nil => simp [readPrefix,den_pos]
  | cons i is ih =>
    have h := num_le s e hj i
    dsimp only at ih
    obtain ⟨t,lo,hi,b,k,v⟩ := ih
    simp only [readPrefix,List.map_cons,List.sum_cons,List.length_cons]
    split <;> simp only [Nat.add_mul,one_mul] at * <;> omega

def source (i : s.Op) := insert i (s.before i)
noncomputable def blockPass (j : ℕ) (i : s.Op) := readPrefix s e j (source s i).toList

theorem blockPass_ok {j : ℕ} (hj : j < s.q) (i : s.Op) :
    let a := blockPass s e j i
    a.key = s.k e j i ∧ a.total ≤ s.N * den s ∧ a.key ≤ s.N ∧ a.visits ≤ s.N := by
  obtain ⟨t,lo,hi,b,k,v⟩ := readPrefix_ok s e hj (source s i).toList
  let a := blockPass s e j i
  have h : (a.total:ℝ) = (s.pre e j i + s.w e j i) * den s := by
    unfold a blockPass
    rw [t,Finset.sum_map_toList,← s.upto]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun t _ => num_eq s e hj t
  have p : (0:ℝ) < den s := by exact_mod_cast den_pos s
  have low : (a.key:ℝ) ≤ s.pre e j i + s.w e j i := by
    apply le_of_mul_le_mul_right _ p
    rw [← h]
    exact_mod_cast lo
  have high : s.pre e j i + s.w e j i < (a.key:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ p.le
    rw [← h]
    exact_mod_cast hi
  have size : (source s i).toList.length ≤ s.N := by
    rw [length_toList]
    exact (card_le_univ _).trans s.ops_le
  exact ⟨(Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) a.key])).mpr
    ⟨low,high⟩ |>.symm,b.trans (Nat.mul_le_mul_right _ size),k.trans size,v.le.trans size⟩

theorem prefix_capacity :
    (s.N+1) * den s < 2^(6*input s) := by
  have a : s.N+1 < 2^(input s) := (input_N s).trans_lt Nat.lt_two_pow_self
  have b : den s ≤ 2^(5*input s) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 25 ≤ 2^5) s.q).trans
      (Nat.pow_le_pow_right (by decide) (input_q s))
  rw [show 6*input s = input s + 5*input s by omega,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le a b (by positivity)

end FinalT1.Cost


