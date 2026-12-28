import RouteMatchingSolverGrid
namespace SharpFlow.Tests.Ports.Numbered.Quote
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 2400


/-- Finite solver contract on all restricted rectangular instances.
    Only the integer part of the physical completion time is read.
    No agreement on other extensions of the same array is required. -/
def Matches (R : Solver) (A : Algorithm) : Prop :=
  ∀ (a : Dense) (m n : ℕ), Shape m n a → 2 ≤ n → n ≤ m →
    Eliminate.Restricted (read a) m n → (R a).1 = ⌊A.time m n (read a)⌋₊

/-- The solver's own fixed time bound on all bounded input arrays.
    W is any bound on an entry. This includes unsuccessful advice. -/
def Timed (R : Solver) (c : ℕ) : Prop :=
  ∀ (a : Dense) (m n W : ℕ), Shape m n a →
    (∀ i j, i < m → j < n → read a i j ≤ W) →
    (R a).2 ≤ (m+n+W+2)^c

/-- The argument n is the known width of a row. The solver itself
    receives only a. The remaining operations read the height, form
    the threshold and compare integers. 4^P takes at most P products. -/
def run (R : Solver) (d P n : ℕ) (a : Dense) : Bool × ℕ :=
  let answer := R a
  (decide ((4*d*512^2)*answer.1 ≤ 1*P^3*volume a.size n P),
    answer.2 + 64*(P+1))

def exponent (e c : ℕ) :=
  1 + max ((3+4*(e+4)*3)*c) (7+4*(e+4))

variable {q m n e c P d : ℕ} {A : Algorithm} {R : Solver}

theorem argument_size (hn : 2 ≤ n) (hm : n ≤ m) :
    m+n+((m^2+1)*m+1)+2 ≤ 8*m^3 := by
  have z := Nat.le_self_pow (show 3 ≠ 0 by decide) m
  rw [show (m^2+1)*m=m^3+m by ring]
  omega

theorem price {a : Dense} (time : Timed R c)
    (shape : Shape m n a) (hn : 2 ≤ n) (hm : n ≤ m) (hp : P ≤ n)
    (bounded : ∀ i j, i < m → j < n → read a i j ≤ (m^2+1)*m+1)
    (size : m ≤ 2^((e+4)*P)) (prime : P = Prime.row q+2) :
    (run R d P n a).2 ≤ (q+2)^exponent e c := by
  let k := 4*(e+4)
  have high : m ≤ (q+2)^k := from_prime prime size
  have boot : 64*(P+1) ≤ (q+2)^(7+k) := by
    rw [pow_add]
    apply le_trans (b:=128*m) (by omega)
    exact Nat.mul_le_mul (show 128 ≤ (q+2)^7 from Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 7) high
  have cost : (R a).2 ≤ (q+2)^((3+k*3)*c) := by
    apply (time a m n _ shape bounded).trans
    rw [pow_mul (q+2) (3+k*3)]
    apply Nat.pow_le_pow_left
    apply (argument_size hn hm).trans
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (show 8 ≤ (q+2)^3 from Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 3)
      (Nat.pow_le_pow_left high _)
  let M := max ((3+k*3)*c) (7+k)
  rw [exponent,pow_add,pow_one]
  apply le_trans _ (Nat.mul_le_mul_right ((q+2)^M) (show 2 ≤ q+2 by omega))
  rw [two_mul]
  exact Nat.add_le_add (cost.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (boot.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem compare (matchTime : Matches R A) (r : Grid) (hn : 2 ≤ n) (hm : n ≤ m)
    (strict : Eliminate.Restricted r m n) :
    (run R d P n (pack m n r)).1 =
    decide ((4*d*512^2)*⌊(canonical A).time m n r⌋₊ ≤ 1*P^3*volume m n P) := by
  have shape := pack_shape m n r
  have correct := matchTime _ _ _ shape hn hm ((cells m n r).symm.restricted strict)
  simp only [run,shape.1,correct,canonical]

end SharpFlow.Tests.Ports.Numbered.Quote
#print axioms SharpFlow.Tests.Ports.Numbered.Quote.price

