import RouteMatchingSolverPrice
namespace SharpFlow.Tests.Ports.Numbered.Quote.Rational
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open Finset

/-- One bit even for zero. The quotient is obtained by binary long
division, never by repeated subtraction of the original numerator. -/
def width (a : ℕ) := a.log2 + 1

structure Step where
  quotient : ℕ
  remainder : ℕ
  work : ℕ

/-- Each input digit shifts the two registers, compares the partial
remainder to the divisor, conditionally subtracts and appends a bit.
Eight full passes over the registers per digit suffice. The base pass
initializes the two registers. Inputs are read by binary shifts. -/
def division (den w : ℕ) : ℕ → ℕ → Step
  | 0,_ => ⟨0,0,2*w⟩
  | k+1,x =>
    let u := division den w k (x/2)
    let r := 2*u.remainder + x%2
    if r < den then ⟨2*u.quotient,r,u.work+8*w⟩
    else ⟨2*u.quotient+1,r-den,u.work+8*w⟩

theorem division_eq (d w k x : ℕ) (pos : 0 < d) (small : x < 2^k) :
    let s := division d w k x
    x = s.quotient*d + s.remainder ∧ s.remainder < d ∧
    s.work = 2*w+k*(8*w) := by
  induction k generalizing x with
  | zero =>
    simp only [division]
    rw [pow_zero] at small
    exact ⟨by omega,pos,by omega⟩
  | succ k ih =>
    have h : x / 2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      (by rwa [pow_succ] at small)
    obtain ⟨a,b,c⟩ := ih _ h
    simp only [division,Nat.succ_mul k (8*w)]
    split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] <;> omega

theorem division_floor (d w k x : ℕ) (pos : 0 < d) (small : x < 2^k) :
    (division d w k x).quotient = ⌊(x:ℝ) / d⌋₊ := by
  obtain ⟨a,b,_⟩ := division_eq d w k x pos small
  rw [Nat.floor_div_eq_div]
  exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)).symm

/-- All digit steps fit the stated common register width. The quantity
before conditional subtraction is strictly below 2d. -/
theorem register_bound {x d k w : ℕ} (pos : 0 < d) (h : x < 2^k)
    (a : k ≤ w) (b : width d + 1 ≤ w) :
    let s := division d w k x
    s.quotient < 2^w ∧ s.remainder < 2^w ∧
      ∀ bit : ℕ, bit < 2 → 2*s.remainder + bit < 2^w := by
  obtain ⟨e,t,_⟩ := division_eq d w k x pos h
  have u := Nat.mul_le_mul_left (division d w k x).quotient pos
  have v := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) a)
  have z : d < 2^(width d) := Nat.lt_log2_self
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) b
  rw [pow_succ] at g
  exact ⟨by omega,by omega,fun bit hb => by omega⟩

structure Answer where
  numerator : ℕ
  denominator : ℕ
  elapsed : ℕ

def Answer.bits (s : Answer) := width s.numerator + width s.denominator + 1
def Answer.roundDown (s : Answer) : Step :=
  division s.denominator s.bits (width s.numerator) s.numerator

theorem Answer.floor (s : Answer) (h : 0 < s.denominator) :
    s.roundDown.quotient = ⌊(s.numerator:ℝ) / s.denominator⌋₊ :=
  division_floor _ _ _ _ h Nat.lt_log2_self

theorem Answer.cost (s : Answer) (h : 0 < s.denominator) :
    s.roundDown.work ≤ 2*s.bits + s.bits*(8*s.bits) := by
  have e := (division_eq s.denominator s.bits (width s.numerator)
    s.numerator h Nat.lt_log2_self).2.2
  unfold roundDown
  rw [e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold bits;omega)) _
#print axioms Answer.floor
#print axioms Answer.cost
end SharpFlow.Tests.Ports.Numbered.Quote.Rational
