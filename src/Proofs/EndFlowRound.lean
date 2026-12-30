import EndFlowFinal

/-! Compute all nominal exponents by repeated doubling on integers,
    with no dependence on the size of the processing times.
    The initial comparison forming max u 1 is included. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open scoped Classical


def doubleLoop (x u : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,max u 1,1)
  | n+1 =>
    let a := doubleLoop x u n
    if a.2.1 < x then (a.1+1, a.2.1+a.2.1, a.2.2+3)
    else (a.1,a.2.1,a.2.2+1)

theorem double_spec (x u n : ℕ) :
    (doubleLoop x u n).1 = min n (exponent x u) ∧
    (doubleLoop x u n).2.1 = 2^(doubleLoop x u n).1 * max u 1 ∧
    (doubleLoop x u n).2.2 ≤ 1 + 3*n := by
  induction n with
  | zero => simp [doubleLoop]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [doubleLoop]
    split
    · rename_i lt
      have h : (doubleLoop x u n).1 < exponent x u := by
        by_contra! ge
        have first : x ≤ 2^exponent x u * max u 1 := Nat.find_spec (exists_scale x u)
        exact not_le_of_gt lt (first.trans
          ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) ge)).trans_eq b.symm))
      dsimp only
      refine ⟨by omega,?_,by omega⟩
      rw [pow_succ]
      rw [b]
      ring
    · rename_i ge
      have h : exponent x u ≤ (doubleLoop x u n).1 := by
        apply Nat.find_min' (exists_scale x u)
        rw [← b]
        exact le_of_not_gt ge
      dsimp only
      exact ⟨by omega,b,by omega⟩

noncomputable section
variable {s : Shop}

def entryExp (s : Shop) (i j : ℕ) :=
  doubleLoop (s.p i j * s.m) (A s * B s) (K s)

theorem rounded_input {i j : ℕ} (hi : i < s.m) (hj : j < s.n) :
    (entryExp s i j).1 = roundExp s (s.p i j) := by
  have h : roundExp s (s.p i j) ≤ K s := by
    apply Compression.minimal
    calc
      _ ≤ B s * (K s * A s) := Nat.mul_le_mul (entry_bound hi hj) (bounds s).2.2.2.1
      _ = K s * (A s * B s) := by ring
      _ ≤ 2^K s * (A s * B s) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  unfold entryExp
  rw [(double_spec _ _ _).1]
  exact min_eq_right h

def horizonExp (s : Shop) := doubleLoop (5*K s) 1 (5*K s)

theorem horizon_input (s : Shop) : (horizonExp s).1 = (build s).H := by
  rw [horizonExp,(double_spec _ _ _).1]
  exact min_eq_right ((dyadic _ _).mpr Nat.lt_two_pow_self.le)

def roundingWork (s : Shop) :=
  (horizonExp s).2.2 + 2 +
    ∑ j ∈ range s.n, ∑ i ∈ range s.m, ((entryExp s i j).2.2+1)

theorem rounding_cost (s : Shop) (hn : 0 < s.n) : roundingWork s ≤ 23*(s.n*s.m)^2 := by
  have b (j : ℕ) (i : ℕ) : (entryExp s i j).2.2+1 ≤ 2+3*K s :=
    Nat.add_le_add_right (double_spec _ _ _).2.2 1 |>.trans_eq (by ring)
  have l := sum_le_sum (s:=range s.n) (fun j _ =>
    sum_le_sum (s:=range s.m) (fun i _ => b j i))
  simp only [sum_const,card_range,smul_eq_mul,← mul_assoc] at l
  have t : (horizonExp s).2.2 ≤ 1+3*(5*K s) := (double_spec _ _ _).2.2
  have lo : K s ≤ s.n*s.m := (bounds s).2.1.trans (Nat.le_mul_of_pos_left _ hn)
  have hi := Nat.mul_le_mul_left (s.n*s.m) lo
  have p : 1 ≤ s.n*s.m := Nat.mul_pos hn s.pos
  have q : s.n*s.m ≤ (s.n*s.m)^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ p
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right t 2) l)
  nlinarith


end
end FlowShop.Whole

