import SmallWindow

namespace SharpFlow
namespace Routes
open FlowShop.Compose Finset
variable {m n P J T C : ℕ} {s : Grid} {r : Routes m n P}

/-- A subline and its small window, in units of 1/(2D).
    Every selected owner of a private machine starts in this window
    and completes by its right endpoint. -/
structure Slice (r : Routes m n P) (s : Grid) (J T : ℕ) where
  D : ℕ
  base : ℕ
  positive : 0 < D
  events : Finset ℕ
  pos : ℕ → ℕ
  valid : ∀ i ∈ events, i < m ∧ pos i < J
  inside : ∀ i ∈ events, base ≤ 2*D*s i (r.owner i) ∧
    2*D*(s i (r.owner i)+r.matrix i (r.owner i)) ≤ base+T
  position : ∀ i ∈ events, ∀ k ∈ events, pos i < pos k → i < k
  level : ∀ i ∈ events, ∀ k ∈ events, pos i = pos k → r.exponent i < r.exponent k → i < k

namespace Slice
open Window
variable (b : Slice r s J T)
def width (i : ℕ) := stepAt m n b.D (r.exponent i)

theorem ordered {i k : ℕ} (h : b.width i ≤ b.width k) : r.exponent i ≤ r.exponent k := by
  by_contra! rev
  have : b.width k < b.width i := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide) rev) (Nat.succ_pos _)) b.positive
  omega

theorem lt {i k : ℕ} (h : b.width i < b.width k) : r.exponent i < r.exponent k := by
  apply lt_of_le_of_ne (b.ordered h.le)
  intro e
  exact h.ne (by unfold width; rw [e])

def window : Window J T where
  events := b.events
  pos := b.pos
  width := b.width
  time := fun i => 2*b.D*s i (r.owner i)-b.base
  bounds := by
    intro i hi
    obtain ⟨low,high⟩ := b.inside i hi
    rw [matrix,if_pos rfl,work,mul_add,mul_add,mul_one,mul_assoc 2 b.D ((n*m+1)*4^r.exponent i)] at high
    refine ⟨(b.valid i hi).2,Nat.mul_pos b.positive
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))),?_⟩
    unfold width stepAt
    omega
  divides := by
    intro i _ k _ h
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (pow_dvd_pow 4 (b.ordered h)))
  space := by
    intro i _ k _ h
    have le : 4^(r.exponent i+1) ≤ (4:ℕ)^(r.exponent k) :=
      Nat.pow_le_pow_right (by decide) (b.lt h)
    unfold width stepAt
    calc
      _ = b.D*((n*m+1)*4^(r.exponent i+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)

def onSchedule (h : Schedule r.matrix s m n C) : OnSchedule b.window r s C where
  D := b.D
  base := b.base
  posD := b.positive
  schedule := h
  event := by
    intro i hi
    exact ⟨(b.valid i hi).1,Nat.sub_add_cancel (b.inside i hi).1,rfl⟩
  position := b.position
  level := fun i hi k hk p w => b.level i hi k hk p (b.lt w)

end Slice
end Routes
end SharpFlow
