import T4.Gap

namespace FinalT4

abbrev Dense := List (List Nat)

def Separates (j : Dense → Bool) :=
  ∀ {D : Type} [Catalog D] [Fintype D] (P : D → D → Nat), Balanced P →
    (RealBest P 6 → j (dense P) = true) ∧ (RealBest P 8 → j (dense P) = false)

/-- Only the two promised optimum values are needed. A feasible horizon
suffices, so any solver returning the cost of its own schedule qualifies. -/
def Approximates (ρ : ℝ) (solve : Dense → Nat × Nat) :=
  ∀ {D : Type} [Catalog D] [Fintype D] (P : D → D → Nat), Balanced P →
    ∀ T : ℝ, (T = 6 ∨ T = 8) → RealBest P T →
      let v := solve (dense P)
      0 < v.2 ∧ RealFeasible P ((v.1:ℝ) / v.2) ∧ (v.1:ℝ) / v.2 ≤ ρ*T

def belowEight (solve : Dense → Nat × Nat) (a : Dense) :=
  let v := solve a
  decide (v.1 < 8*v.2)

private theorem below_iff {x y : Nat} (hy : 0 < y) :
    x < 8*y ↔ (x:ℝ) / y < 8 := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hy)]
  rw [← Nat.cast_lt (α:=ℝ) (m:=x) (n:=8*y)]
  simp only [Nat.cast_mul,Nat.cast_ofNat]

theorem gap_of_ratio {ρ : ℝ} {solve : Dense → Nat × Nat}
    (lt : ρ < 4/3) (qual : Approximates ρ solve) : Separates (belowEight solve) := by
  intro D _ _ P hp
  constructor
  · intro h
    obtain ⟨hy,_,hq⟩ := qual P hp 6 (Or.inl rfl) h
    have h₆ : ρ*6 < 8 := calc
      _ < (4/3:ℝ)*6 := mul_lt_mul_of_pos_right lt (by norm_num)
      _ = 8 := by norm_num
    exact decide_eq_true ((below_iff hy).mpr (lt_of_le_of_lt hq h₆))
  · intro h
    obtain ⟨hy,hq,_⟩ := qual P hp 8 (Or.inr rfl) h
    exact decide_eq_false (fun u => (not_lt_of_ge (h.2 _ hq)) ((below_iff hy).mp u))

/- Binary output is read least-significant bit first. Zero has an empty
payload, and each of the two streams has a terminator. Division by two
and remainder modulo two remove/read one bit of the current stream. -/
def digits (n : Nat) : Nat :=
  if n = 0 then 0 else digits (n/2) + 1
termination_by n
decreasing_by omega

theorem digits_iff (n k : Nat) : digits n ≤ k ↔ n < 2^k := by
  induction k generalizing n with
  | zero =>
    rw [digits,Nat.pow_zero]
    split <;> omega
  | succ k ih =>
    rw [digits,Nat.pow_succ]
    split
    · rename_i h
      have hp : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    · rw [Nat.succ_le_succ_iff,ih]
      omega

def outputBits (v : Nat × Nat) := digits v.1 + digits v.2 + 2

/-- The accumulator records the order of the already consumed low bits.
When the current bits differ they supersede the previous comparison. -/
def binaryLt (x y : Nat) (acc : Bool) : Bool × Nat :=
  if x = 0 then (if y = 0 then acc else true,4)
  else
    let a := if x%2 = y%2 then acc else decide (x%2 < y%2)
    let r := binaryLt (x/2) (y/2) a
    (r.1,r.2+10)
termination_by x
decreasing_by omega

theorem binaryLt_spec (x y : Nat) (acc : Bool) :
    ((binaryLt x y acc).1 = true ↔ x < y ∨ (x = y ∧ acc = true)) ∧
    (binaryLt x y acc).2 ≤ 10*digits x+4 := by
  induction x using Nat.strong_induction_on generalizing y acc with
  | h x ih =>
    rw [binaryLt,digits]
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · simp [hy]
      · have yp : 0 < y := by omega
        simp [hy,yp]
    · simp only [if_neg hx]
      let a := if x%2 = y%2 then acc else decide (x%2 < y%2)
      obtain ⟨he,hc⟩ := ih (x/2) (by omega) (y/2) a
      refine ⟨he.trans ?_,by unfold a at hc; omega⟩
      unfold a
      split <;> cases acc <;> simp <;> omega

/-- Shift by three by emitting three zeros, then copy the denominator.
The shift is budgeted at two steps per copied bit plus fixed overhead. -/
def runBelow (s : Dense → (Nat × Nat) × Nat) (a : Dense) : Bool × Nat :=
  let z := s a
  let t := binaryLt z.1.1 (z.1.2 <<< 3) false
  (t.1,z.2+t.2+2*digits z.1.2+10)

theorem runBelow_eq (s : Dense → (Nat × Nat) × Nat) (a : Dense) :
    (runBelow s a).1 = belowEight (fun x => (s x).1) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [runBelow,belowEight,(binaryLt_spec _ _ _).1,decide_eq_true_eq,
    Bool.false_eq_true,and_false,or_false,Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem runBelow_cost (s : Dense → (Nat × Nat) × Nat) (a : Dense)
    (size : outputBits (s a).1 ≤ (s a).2) :
    (runBelow s a).2 ≤ 32*((s a).2+1) := by
  have h := (binaryLt_spec (s a).1.1 ((s a).1.2 <<< 3) false).2
  unfold outputBits at size
  simp only [runBelow]
  omega

end FinalT4
