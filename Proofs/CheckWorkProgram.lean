import CheckWorkWidth

namespace SharpFlow.Advice.Eliminate.CheckWork

/-- The dimensions and both input lengths are themselves fixed programs. -/
def dR : Dim := .cover (.pred (.power .param 1819))
def dA : Dim := .mul (.lit (2^26)) (.power (.cover (.pred (.power .param 60))) 13)
def dQ : Dim := .power .param 500
def dW : Dim := .pred (.cover .param)
def dT : Dim := .mul (.mul dW dQ) dA
def dX : Dim := .mul (.mul dR dW) dA
def dY : Dim := .add (.mul (.add dT (.lit 1)) dQ) dQ

namespace Build
open Code

def index (d : Dim) (r j : Code) := op .add j (op .mul (num d) r)
def ok (t : Bool) (d n : Dim) := sum d (op .ne
    (sum n (bit t (index n (idx 1) (idx 0)))) (num (.lit 1)))

def init := bit true (op .add (num (.mul (.add dT (.lit 1)) dQ)) (idx 0))
def output := bit true (index dQ (num dT) (idx 0))

/-- At a letter iteration, 0,1,2,3,4 are respectively the letter,
destination, source, layer and, in the row case, row. -/
def arc := bit true (index dQ (index dA (index dQ (idx 3) (idx 2)) (idx 0)) (idx 1))
def useLetter := bit false (index dA (index dW (idx 4) (idx 3)) (idx 0))
def count (mask : Code) := mat dW dQ init (sum dA (op .mul mask arc)) output
def fresh := count (num (.lit 1))
def hits := sum dR (count useLetter)
def scale := num (.power .param 110)
def base := power dA dW
def compare := op .lt (op .mul (op .add (op .mul fresh scale) base) (num dR))
  (op .mul hits (op .mul base scale))

end Build

def verifier : Code :=
  .zero (Build.ok false (.mul dR dW) dA)
    (.zero (Build.ok true (.add dT (.lit 1)) dQ) Build.compare (.num (.lit 0)))
    (.num (.lit 1))

def run (i : Nat) (x w : Bits) := decide (verifier.eval i x w [] = 1)

/-- The same program runs at all input lengths. Padded word cost includes
both tape scans and dimension computations. A register occupies at most
width+1 bits. The enlarged word also accommodates counters and addresses.
The tariff includes schoolbook multiplication of padded words. -/
def words (e : Code) (i n : Nat) := n + i + 2 + e.work i n
def size (e : Code) (i n : Nat) := words e i n + e.width i 0 + 2
def bill (e : Code) (i n : Nat) := words e i n * (16 * (size e i n)^2)

theorem bound (e : Code) {f : Nat → Nat} (hf : Small f) :
    Small fun i => bill e i (f i) := by
  have a : Small fun i => words e i (f i) :=
    ((hf.add Small.par).add (e.work_small hf)).mono (fun i => by
      unfold words; omega)
  have b : Small fun i => size e i (f i) :=
    (a.add (e.width_small (Small.const 0))).add (Small.const 2)
  exact a.mul ((Small.const 16).mul (b.pow 2))

theorem fits (e : Code) (i : Nat) (x w : Bits) :
    e.eval i x w [] < 2^size e i (x.length+w.length) := by
  have h : Scope [] 0 := by intro j; simp [Fits]
  have b : e.eval i x w [] ≤ 2^(e.width i 0) := e.fits i x w h
  have t : e.eval i x w [] < 2^(e.width i 0 + 1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (e.width i 0)
    omega
  exact Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (by unfold size; omega))

end SharpFlow.Advice.Eliminate.CheckWork

