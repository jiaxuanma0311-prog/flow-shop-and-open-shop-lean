import T1.Layout
import T1.RoundBounds

namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (v : Bool) (li : Li)

def step (j : ℕ) (y : s.Op → ℤ) :=
  let out := call li (s.layout v j y)
  shift y (fun i => out.sign (s.block (s.e v) j i)) (2^j)

def forward : ℕ → (s.Op → ℤ)
  | 0 => fun i => s.initial (s.e v) i
  | t+1 => s.step v li (s.q-(t+1)) (forward t)

def x (j : ℕ) := s.forward v li (s.q-j)
def table (j : ℕ) := s.layout v j (s.x v li (j+1))
def answer (j : ℕ) := call li (s.table v li j)
def plus (j : ℕ) (i : s.Op) := (s.answer v li j).sign (s.block (s.e v) j i)
def z (i : s.Op) := label (fun j => (s.x v li j i).toNat) (s.e v i)

theorem start_pos (i : s.Op) : s.x v li s.q i = (s.initial (s.e v) i : ℤ) := by
  rw [x,Nat.sub_self,forward]

theorem step_eq (j : ℕ) (hj : j < s.q) :
    s.x v li j = shift (s.x v li (j+1)) (s.plus v li j) (2^j) := by
  unfold x
  rw [show s.q - j = s.q - (j+1) + 1 by omega,forward,show s.q - (s.q - (j+1) + 1) = j by omega]
  rfl

theorem x_nonneg (j : ℕ) (hj : j ≤ s.q) (i : s.Op) : 0 ≤ s.x v li j i := by
  induction hj using Nat.decreasingInduction with
  | self => rw [s.start_pos]; positivity
  | of_succ j hj ih =>
    rw [s.step_eq v li j hj,shift]
    apply add_nonneg ih
    split <;> first | exact le_rfl | positivity

theorem moving (i : s.Op) :
    Moving (fun j => (s.x v li j i).toNat) (fun j => s.plus v li j i) s.q := by
  intro j hj
  have pos := s.x_nonneg v li (j+1) hj i
  simp only [s.step_eq v li j hj,shift]
  split
  · have ord : 0 ≤ (2:ℤ)^j := by positivity
    have coe : ((2^j:ℕ):ℤ) = (2:ℤ)^j := by norm_cast
    omega
  · simp

theorem route (i t : s.Op) (lt : i.val < t.val) (same : s.job i.val = s.job t.val) :
    s.z v li i < s.z v li t := by
  refine increasing_labels (s.moving v li i) (s.moving v li t)
    (s.changed (s.e v) i t) ?_ (s.lt_q v i) (s.lt_q v t) ?_
  · intro j _ diff
    exact decide_eq_true (fun eq => diff (congrArg (s.answer v li j).sign eq))
  · simpa only [s.start_pos,Int.toNat_natCast] using s.space (s.e v) same lt (s.lt_q v t)

theorem x_max (j : ℕ) (hj : j ≤ s.q) (i : s.Op) : (s.x v li j i).toNat ≤ 160*s.m := by
  have a := (drift (s.moving v li i) j hj).1
  have b := (drift (s.moving v li i) s.q le_rfl).2
  rw [s.start_pos,Int.toNat_natCast] at b
  have := s.initial_le (s.e v) (s.nominal v) i
  have := s.two_q
  omega

set_option maxHeartbeats 800000 in
theorem signed_cell (m a j : ℕ) (ha : a ≤ j) :
    SignedRows (fun i => if s.mac i.val = m ∧ s.e v i = a then s.c v i else 0)
      (s.x v li (j+1)) (s.plus v li j) (2^a) (j-a) :=
  by
    have h := (li_spec li (s.table v li j) (s.legal v j (s.x v li (j+1)))).1
    exact signed_rows (a := s.table v li j) (s := (s.answer v li j).sign)
      (active := fun i => s.mac i.val = m ∧ s.e v i = a)
      h (s.indexed v j (s.x v li (j+1)) m a ha)

end
end FinalT1.Shop
