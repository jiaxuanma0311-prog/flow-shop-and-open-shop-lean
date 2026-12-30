import RouteMatchingSolverRationalSize
namespace SharpFlow.Tests.Ports.Numbered.Quote.Rational
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open Finset

/-- Only on the promised nonempty rectangles do we require a physical
answer. The solver supplies a nonnegative numerator, a strictly positive
denominator and its elapsed time, including the cost of writing both. -/
def Represents (f : Dense → Answer) (A : Algorithm) : Prop :=
  ∀ a m n, Shape m n a → 2 ≤ n → n ≤ m → Eliminate.Restricted (read a) m n →
    0 < (f a).denominator ∧
    A.time m n (read a) = ((f a).numerator : ℝ) / (f a).denominator

/-- The external running time and output-length premise for the
hypothetical algorithm. Take f.elapsed to be its *actual* execution
time in the chosen model. This file does not certify an arbitrary
function's self-reported running time. -/
def OutputBound (f : Dense → Answer) (C d : ℕ) : Prop :=
  ∀ a m n, Shape m n a → 2 ≤ n → n ≤ m → Eliminate.Restricted (read a) m n →
    (f a).elapsed ≤ C*(inputBits a+1)^d ∧
    (f a).bits ≤ C*(inputBits a+1)^d

/-- Use the quotient as the comparison key only. All scheduling
guarantees still refer to the unrounded physical time. -/
def solver (f : Dense → Answer) : Solver :=
  fun a =>
    let t := guard a
    if t.1 then
      let out := f a
      let r := out.roundDown
      (r.quotient,t.2 + out.elapsed + out.bits + r.work + 1)
    else (0,t.2+1)

def power (C d : ℕ) := 5 + 2*(7+C+6*d)

variable {f : Dense → Answer} {C d : ℕ} {A : Algorithm}

theorem matches_of_output (h : Represents f A) : Matches (solver f) A := by
  intro a m n shape lo hi strict
  obtain ⟨pos,e⟩ := h _ _ _ shape lo hi strict
  have ok : (guard a).1 = true := by
    rw [guard_ok,columns_eq shape (by omega),shape.1]
    exact ⟨shape,lo,hi,strict⟩
  simp only [solver,ok,if_true,e,(f a).floor pos]

theorem scale {m n W : ℕ} {a : Dense} (shape : Shape m n a)
    (bound : ∀ i j, i < m → j < n → read a i j ≤ W) (C d : ℕ) :
    (guard a).2 ≤ (m+n+W+2)^(7+C+6*d) ∧
    C*(inputBits a+1)^d ≤ (m+n+W+2)^(7+C+6*d) := by
  let K := m+n+W+2
  have hk : 2 ≤ K := by unfold K;omega
  constructor
  · exact (guard_power shape W).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · apply le_trans (b:=K^(C+6*d))
    · rw [pow_add,pow_mul]
      exact Nat.mul_le_mul (absorb K C hk) (Nat.pow_le_pow_left (input_power shape bound) d)
    · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem timed (h : Represents f A) (budget : OutputBound f C d) :
    Timed (solver f) (power C d) := by
  intro a m n W shape bound
  let K := m+n+W+2
  let e := 7+C+6*d
  let H := K^e
  have hk : 2 ≤ K := by unfold K; omega
  have h1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have h2 : H ≤ H^2 := Nat.le_self_pow (by decide) _
  have target : 32*H^2 ≤ K^(power C d) := by
    have lo : 32 ≤ K^5 := Nat.pow_le_pow_left hk 5
    apply (Nat.mul_le_mul_right _ lo).trans_eq
    change K^5 * (K^e)^2 = K^(5 + 2*e)
    rw [Nat.mul_comm 2 e,Nat.pow_add K 5 (e*2),Nat.pow_mul K e 2]
  obtain ⟨g,p⟩ := scale shape bound C d
  change (guard a).2 ≤ H at g
  change C*(inputBits a+1)^d ≤ H at p
  apply le_trans _ target
  unfold solver
  dsimp only
  split
  · rename_i ok
    obtain ⟨real,lo,hi,valid⟩ := guard_ok.mp ok
    have pos := (h _ _ _ real lo hi valid).1
    obtain ⟨run,output⟩ := budget _ _ _ real lo hi valid
    have small := output.trans p
    have z := (f a).cost pos
    have zz : (f a).bits * (8*(f a).bits) ≤ 8*H^2 :=
      (Nat.mul_le_mul small (Nat.mul_le_mul_left _ small)).trans_eq (by rw [pow_two H,Nat.mul_left_comm H 8 H])
    dsimp only
    omega
  · dsimp only;omega

theorem from_output (h : Represents f A) (budget : OutputBound f C d) :
    Matches (solver f) A ∧ Timed (solver f) (power C d) :=
  ⟨matches_of_output h,timed h budget⟩

noncomputable def physical (f : Dense → Answer) (start : Plan) : Algorithm where
  start m n r := start (pack m n r)
  time m n r := ((f (pack m n r)).numerator : ℝ) / (f (pack m n r)).denominator

theorem from_dense (start : Plan) (budget : OutputBound f C d)
    (pos : ∀ a m n, Shape m n a → 2 ≤ n → n ≤ m → Eliminate.Restricted (read a) m n →
      0 < (f a).denominator) :
    Matches (solver f) (physical f start) ∧ Timed (solver f) (power C d) := by
  apply from_output _ budget
  intro a m n shape lo hi strict
  refine ⟨pos _ _ _ shape lo hi strict,?_⟩
  simp only [physical,shape.repack]

#print axioms from_output
#print axioms from_dense
end SharpFlow.Tests.Ports.Numbered.Quote.Rational
