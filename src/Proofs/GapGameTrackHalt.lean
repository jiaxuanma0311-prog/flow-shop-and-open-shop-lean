import GapGameTrackTape

namespace SharpFlow.Advice.Eliminate.Closing.Track
noncomputable section
namespace Tape
variable {Q : Type} (A : Tape Q)

def blank := A.start false false false false

def Quiet := A.update (fun _ => A.blank) = A.blank ∧ A.out A.blank = (false,false)

theorem outside (quiet : A.Quiet) (q : ℕ) (x : Bits) (split : q ≤ x.length)
    (t i : ℕ) (big : x.length+t < i) :
    A.run q x.length x t i = A.blank := by
  induction t generalizing i with
  | zero =>
    simp only [run,atBit,List.getElem?_eq_none (by omega : x.length ≤ i),Option.getD_none]
    simp [blank,show i ≠ 0 by omega,show i ≠ q by omega,show i ≠ x.length by omega]
  | succ t ih =>
    rw [run]
    apply Eq.trans _ quiet.1
    apply congrArg A.update
    funext d
    apply ih
    cases d <;> simp only [Move.index] <;> omega

/-- Check just a finite segment at one candidate halt time, plus one
boundary cell to rule out activity entering the blank tail. -/
def Halts (q : ℕ) (x : Bits) (t : ℕ) (p : ℕ × ℕ) : Prop :=
  let w := x.length+t+1
  p.1 < 2^w ∧ p.2 < 2^w ∧
    (∀ i ≤ w, A.run q x.length x (t+1) i = A.run q x.length x t i) ∧
    (∀ i < w, A.out (A.run q x.length x t i) = (p.1.testBit i,p.2.testBit i))

theorem stable_of_halt {q t T : ℕ} {x : Bits} {p : ℕ × ℕ}
    (quiet : A.Quiet) (split : q ≤ x.length) (halt : A.Halts q x t p)
    (enough : x.length+t+1 ≤ T) : A.Stable q x.length x T p := by
  obtain ⟨hl,hr,fixed,answer⟩ := halt
  have freeze : A.run q x.length x (t+1) = A.run q x.length x t := by
    funext i
    by_cases h : i ≤ x.length+t+1
    · exact fixed i h
    rw [A.outside quiet _ _ split _ _ (by omega),A.outside quiet _ _ split _ _ (by omega)]
  have forever (s : ℕ) (le : t ≤ s) : A.run q x.length x s = A.run q x.length x t := by
    induction s, le using Nat.le_induction with
    | base => rfl
    | succ s _ ih =>
      apply Eq.trans _ freeze
      funext i
      rw [run,ih]
      rfl
  have lift := Nat.pow_le_pow_right (by decide : 0 < 2) enough
  refine ⟨hl.trans_le lift,hr.trans_le lift,?_⟩
  intro s hs i
  rw [forever s (by omega)]
  by_cases h : i < x.length+t+1
  · exact answer i h
  have ib := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h)
  rw [A.outside quiet _ _ split _ _ (by omega),quiet.2,
    Nat.testBit_lt_two_pow (hl.trans_le ib), Nat.testBit_lt_two_pow (hr.trans_le ib)]

#print axioms stable_of_halt
end Tape
end
end SharpFlow.Advice.Eliminate.Closing.Track
