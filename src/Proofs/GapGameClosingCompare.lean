import GapGameClosingMachine
namespace SharpFlow.Advice.Eliminate.Closing
open Sampling.Build

def advance (x y : Port) (tie : Net Port) :=
  let a := (Net.ret x).neg
  let b := Net.ret y
  (a.conj b).disj ((a.disj b).conj tie)

theorem advance_run (x y : Port) (tie : Net Port) (r : Port → Bool) :
    (advance x y tie).run r = carry (!(r x)) (r y) (tie.run r) := by
  simp [advance,Net.run,carry]

theorem advance_size (x y : Port) (tie : Net Port) :
    (advance x y tie).size = tie.size + 12 := by
  simp [advance,Net.size]
  omega

def scan (a b : ℕ → Port) : ℕ → ℕ → Net Port → Net Port
  | 0,_,tie => tie
  | n+1,i,tie => scan a b n (i+1) (advance (a i) (b i) tie)

theorem scan_size (a b : ℕ → Port) (n i : ℕ) (tie : Net Port) :
    (scan a b n i tie).size = tie.size + n*12 := by
  induction n generalizing i tie with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih,advance_size]
    omega

theorem scan_run (a b : ℕ → Port) (r : Port → Bool) (n i x y : ℕ) (tie : Net Port)
    (hx : x < 2^n) (hy : y < 2^n)
    (bx : ∀ j < n, r (a (i+j)) = x.testBit j)
    (by' : ∀ j < n, r (b (i+j)) = y.testBit j) :
    (scan a b n i tie).run r = lex x y (tie.run r) := by
  induction n generalizing i x y tie with
  | zero =>
    have ex : x = 0 := by simpa using hx
    have ey : y = 0 := by simpa using hy
    simp [ex,ey,lex,scan]
  | succ n ih =>
    have qx : x / 2 < 2^n := by rw [pow_succ] at hx; omega
    have qy : y / 2 < 2^n := by rw [pow_succ] at hy; omega
    have start₁ : r (a i) = x.testBit 0 := bx 0 (by omega)
    have start₂ : r (b i) = y.testBit 0 := by' 0 (by omega)
    rw [scan,ih (i+1) (x/2) (y/2) _ qx qy,advance_run,start₁,start₂,lex_step]
    · intro j hj
      rw [show i+1+j=i+(j+1) by omega,bx _ (by omega),Nat.testBit_succ]
    · intro j hj
      rw [show i+1+j=i+(j+1) by omega,by' _ (by omega),Nat.testBit_succ]

namespace Machine
variable (M : Machine)

def compare (t : ℕ) :=
  scan (fun i => M.raw i M.lhs) (fun i => M.raw i M.rhs) t 0 (.ret (.lit true))

/-- Both input polarities are available before the uniform local updates. -/
def dualLayer (N : ℕ) : Layer := List.ofFn (fun i : Fin N => (Port.key i,Port.key i))

def liftInput : Port → Port
  | .key i => .bit i
  | p => p

theorem initial_eq (q n N : ℕ) (x : Bits) (i : ℕ) (hi : i+0 < N) (k : Fin M.w) :
    read x (Program.step x x (dualLayer N)) (M.initial q n i k) = M.stage q n x 0 i k := by
  have small : i < N := hi
  rw [stage,initial]
  cases M.boot k <;> simp [Init.atPos,Init.value,read,atBit,Program.step,dualLayer,small,nand]

def circuit (q n t : ℕ) :=
  Program.build liftInput [] (M.evolve (2*t) (M.initial q n) t (M.compare t)) (dualLayer (2*t))

def outputs (q n t : ℕ) (x : Bits) (p : ℕ × ℕ) :=
  p.1 < 2^t ∧ p.2 < 2^t ∧
    (∀ i < t, M.stage q n x t i M.lhs = p.1.testBit i) ∧
    (∀ i < t, M.stage q n x t i M.rhs = p.2.testBit i)

theorem correct {q n t : ℕ} {x : Bits} {p : ℕ × ℕ} (ht : 0 < t)
    (value : M.outputs q n t x p) :
    (M.circuit q n t).run (read [] x) = decide (p.1 ≤ p.2) := by
  obtain ⟨out,e,ok⟩ := M.evolves q n x (2*t) t (M.compare t) 0 (M.initial q n)
    (Program.step x x (dualLayer (2*t))) (M.initial_eq q n (2*t) x) ht
  obtain ⟨xbound,ybound,bx,by'⟩ := value
  rw [circuit,Program.build_eval liftInput [] _ _ x x (read [] x)
    (by intro a;cases a <;> rfl),List.map_nil,List.nil_append,e,compare,scan_run _ _ _ _ _ p.1 p.2 _ xbound ybound]
  · apply Bool.eq_iff_iff.mpr
    change decide (p.1 < p.2 ∨ p.1 = p.2 ∧ true = true) = true ↔ _
    simp [le_iff_lt_or_eq]
  · intro j hj
    simpa only [zero_add] using (ok (0+j) (by omega) M.lhs).trans
      (by simpa only [zero_add] using bx j hj)
  · intro j hj
    simpa only [zero_add] using (ok (0+j) (by omega) M.rhs).trans
      (by simpa only [zero_add] using by' j hj)

def exponent (c : ℕ) := 2*c + (2*M.w+14)

theorem size (q n c : ℕ) :
    (M.circuit q n ((q+2)^c)).size ≤ (q+2)^(M.exponent c) := by
  let t := (q+2)^c
  have tp : 1 ≤ t := Nat.pow_pos (by omega)
  rw [circuit,Program.build_size,dualLayer,List.length_ofFn,evolve_size,compare,scan_size,Net.size,exponent,pow_add,
    Nat.mul_comm 2 c,pow_mul]
  have sq : t ≤ t^2 := by nlinarith
  have bound : 2*M.w+14 ≤ (q+2)^(2*M.w+14) :=
    (Nat.lt_two_pow_self (n:=2*M.w+14)).le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ = t^2*(2*M.w) + t*14 := by unfold t; ring
    _ ≤ t^2*(2*M.w) + t^2*14 := Nat.add_le_add_left (Nat.mul_le_mul_right _ sq) _
    _ = t^2*(2*M.w+14) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

#print axioms correct
#print axioms size
end Machine
end SharpFlow.Advice.Eliminate.Closing
