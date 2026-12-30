import CheckWorkLayout
set_option exponentiation.threshold 3000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace SharpFlow.Advice.Eliminate.CheckWork

theorem layer_zero {m : ℕ} (init c) (q : Fin m) :
    (layers m init c 0)[q.val]?.getD 0 = init q := by
  rw [layers,List.getElem?_ofFn,dif_pos q.isLt]
  rfl

theorem layer_step {m : ℕ} (init c) (k : ℕ) (q : Fin m) :
    (layers m init c (k+1))[q.val]?.getD 0 =
    total m (fun j => c k q j * (layers m init c k)[j]?.getD 0) := by
  rw [layers,List.getElem?_ofFn,dif_pos q.isLt]
  rfl

/-- The mask is identically one for independent counting and is the x bit at
(r,k,a) for a deterministic row. -/
def trans (i k q a : ℕ) := addr (A i) (addr (Q i) k q) a
def coeff (i : ℕ) (w : Bits) (mask : ℕ → ℕ → ℕ) (k q j : ℕ) :=
  total (A i) fun a => mask k a * input w (addr (Q i) (trans i k q a) j)
def initial (i : ℕ) (w : Bits) (q : ℕ) := input w ((numT i+1)*Q i + q)
def start (i : ℕ) (w : Bits) (q : ℕ) := input w (addr (Q i) (numT i) q)
def score (i : ℕ) (w : Bits) (mask : ℕ → ℕ → ℕ) :=
  product (W i) (Q i) (initial i w) (coeff i w mask) (start i w)

def rowMask (i : ℕ) (x : Bits) (r k a : ℕ) :=
  input x (addr (A i) (addr (W i) r k) a)

def freshCount (i : ℕ) (w : Bits) := score i w fun _ _ => 1
def hitCount (i : ℕ) (x w : Bits) :=
  total (R i) fun r => score i w (rowMask i x r)

def test (i : ℕ) (x w : Bits) : Bool :=
  let base := (A i)^(W i)
  let scale := (i+2)^110
  decide ((freshCount i w * scale + base) * R i < hitCount i x w * (base * scale))

def check (i : ℕ) (x w : Bits) : Bool :=
  if missing (R i * W i) (A i) x = 0 then
    if missing (numT i + 1) (Q i) w = 0 then test i x w else false
  else true

variable {i : ℕ} {w : Bits} {g : Dest i}

def jump (i : ℕ) (g : Dest i) (k : Fin (W i)) (q : Fin (Q i)) (a : Fin (A i)) :=
  g (Fin.castSucc (pair (pair k q) a))

theorem distribute (n m : ℕ) (s v : ℕ → ℕ) (p : ℕ → ℕ → ℕ) :
    total m (fun j => total n (fun a => s a * p a j) * v j) =
      ∑ a : Fin n, s a * total m (fun j => p a j * v j) := by
  simp only [total_eq,Finset.sum_mul,Nat.mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem transfer (hg : Stores w g) (mask : ℕ → ℕ → ℕ)
    (k : Fin (W i)) (q : Fin (Q i)) (v : ℕ → ℕ) :
    total (Q i) (fun j => coeff i w mask k q j * v j) =
      ∑ a : Fin (A i), mask k a * v (jump i g k q a) := by
  refine (distribute (A i) (Q i) (mask k) v
      (fun a j => input w (addr (Q i) (trans i k q a) j))).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (mask k a * ·) (stores_pick hg (Fin.castSucc (pair (pair k q) a)) v)

def entry (i : ℕ) (w : Bits) (mask : ℕ → ℕ → ℕ) (n : ℕ) (q : Fin (Q i)) :=
  (layers (Q i) (initial i w) (coeff i w mask) n)[q.val]?.getD 0

theorem at_start (hg : Stores w g) (mask : ℕ → ℕ → ℕ) :
    score i w mask = entry i w mask (W i) (g (Fin.last _)) :=
  stores_pick hg (Fin.last _) (fun j =>
    (layers (Q i) (initial i w) (coeff i w mask) (W i))[j]?.getD 0)

theorem next (hg : Stores w g) (mask : ℕ → ℕ → ℕ)
    (k : Fin (W i)) (q : Fin (Q i)) :
    entry i w mask (k.val+1) q =
      ∑ a : Fin (A i), mask k a * entry i w mask k (jump i g k q a) := by
  rw [entry,layer_step]
  exact transfer hg mask k q _

end SharpFlow.Advice.Eliminate.CheckWork
