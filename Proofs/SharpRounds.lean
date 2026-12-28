import SharpLift
namespace SharpFlow
open FlowShop.Compose

/-- One private operation per machine. Indices are zero based. -/
structure Plan (m n R V : Nat) where
  owner : Nat → Nat
  line : Nat → Nat
  rnd : Nat → Nat
  index : Nat → Nat
  q : Nat → Nat
  rounds : ∀ i, i < m → rnd i < R
  fits : ∀ i, i < m → (index i + 1)*q i ≤ V
  agree : ∀ i k, i < k → k < m → line i = line k → rnd i = rnd k → q i = q k
  ordered : ∀ i k, i < k → k < m → owner i = owner k →
    rnd i < rnd k ∨ (rnd i = rnd k ∧ line i = line k ∧ index i < index k)
  sorted : ∀ i k, i ≤ k → k < m → line i ≤ line k

namespace Plan
variable {m n R V : Nat} (a : Plan m n R V)
def extra (i j : Nat) := if a.owner i = j then a.q i else 0
def slot (i : Nat) := a.rnd i * V + a.index i * a.q i
def finish (i : Nat) := a.slot i + a.q i
def close (i : Nat) := (a.rnd i + 1) * V
def release (k i : Nat) := if a.line k = a.line i then a.finish k else a.close k

theorem fits_slot {i : Nat} (hi : i < m) :
    a.finish i ≤ a.close i ∧ a.close i ≤ R*V := by
  have e := a.fits i hi
  unfold finish slot close
  have b := Nat.mul_le_mul_right V (a.rounds i hi)
  rw [Nat.succ_mul] at e b ⊢
  omega

theorem release_bounds {k i : Nat} (hk : k < m) :
    a.finish k ≤ a.release k i ∧ a.release k i ≤ a.close k := by
  have := (a.fits_slot hk).1
  unfold release
  split <;> omega

theorem release_mono {k i l : Nat} (h : k < i) (il : i < l) (hl : l < m) :
    a.release k i ≤ a.release k l := by
  have e := a.sorted k i (by omega) (by omega)
  have f := a.sorted i l (by omega) hl
  have g := (a.fits_slot (i:=k) (by omega)).1
  unfold release
  split <;> split <;> omega

theorem release_own {k i : Nat} (h : k < i) (hi : i < m) (same : a.owner k = a.owner i) :
    a.release k i ≤ a.slot i := by
  rcases a.ordered k i h hi same with lt | ⟨rnd, line, rank⟩
  · have b := (a.release_bounds (i:=i) (k:=k) (by omega)).2
    have t := Nat.mul_le_mul_right V (show a.rnd k + 1 ≤ a.rnd i from lt)
    unfold close at b
    unfold slot
    omega
  · have q := a.agree k i h hi line rnd
    unfold release
    rw [if_pos line]
    unfold finish slot
    rw [q, rnd]
    have t := Nat.mul_le_mul_right (a.q i) rank
    rw [Nat.succ_mul] at t
    omega

theorem release_avoids {k i : Nat} (h : k < i) (hi : i < m) :
    a.release k i ≤ a.slot i ∨ a.finish i ≤ a.release k i := by
  have bounds := a.release_bounds (i:=i) (k:=k) (by omega)
  have cap := (a.fits_slot hi).1
  unfold close finish slot at bounds cap
  by_cases left : a.rnd k < a.rnd i
  · have := Nat.mul_le_mul_right V (show a.rnd k + 1 ≤ a.rnd i from left)
    unfold slot
    exact Or.inl (by omega)
  by_cases right : a.rnd i < a.rnd k
  · have := Nat.mul_le_mul_right V (show a.rnd i + 1 ≤ a.rnd k from right)
    unfold finish slot
    exact Or.inr (by omega)
  have eq : a.rnd k = a.rnd i := by omega
  unfold release
  split
  · rename_i line
    have q := a.agree k i h hi line eq
    unfold finish slot
    rw [q, eq]
    by_cases ht : a.index k < a.index i
    · have t := Nat.mul_le_mul_right (a.q i) ht
      rw [Nat.succ_mul] at t
      omega
    · have := Nat.mul_le_mul_right (a.q i) (show a.index i ≤ a.index k by omega)
      omega
  · unfold close finish slot
    rw [eq]
    exact Or.inr cap

/-- Running maximum over private machines strictly preceding i. -/
def past (i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (past i j k) (if a.owner k = j then a.release k i else 0)
def zero (i j : Nat) := a.past i j i
def start (i j : Nat) := if a.owner i = j then a.slot i else a.zero i j

theorem past_spec (i j r : Nat) :
    (∀ k, k < r → a.owner k = j → a.release k i ≤ a.past i j r) ∧
    (a.past i j r = 0 ∨ ∃ k, k < r ∧ a.owner k = j ∧ a.past i j r = a.release k i) := by
  induction r with
  | zero => exact ⟨fun k h => by omega, Or.inl rfl⟩
  | succ r ih =>
    rw [past]
    constructor
    · intro k h hk
      by_cases eq : k = r
      · subst k
        rw [if_pos hk]
        exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih.1 k (by omega) hk) (Nat.le_max_left _ _)
    · by_cases he : a.owner r = j
      · rw [if_pos he]
        by_cases big : a.past i j r ≤ a.release r i
        · exact Or.inr ⟨r, by omega, he, Nat.max_eq_right big⟩
        · rw [Nat.max_eq_left (by omega : a.release r i ≤ a.past i j r)]
          rcases ih.2 with e | ⟨k,h1,h2,h3⟩
          · exact Or.inl e
          · exact Or.inr ⟨k,by omega,h2,h3⟩
      · rw [if_neg he, Nat.max_zero]
        rcases ih.2 with e | ⟨k,h1,h2,h3⟩
        · exact Or.inl e
        · exact Or.inr ⟨k,by omega,h2,h3⟩

theorem zero_le_start {i : Nat} (hi : i < m) (j : Nat) : a.zero i j ≤ a.start i j := by
  unfold start
  split
  · rename_i own
    unfold zero
    rcases (a.past_spec i j i).2 with e | ⟨k,hk,c,e⟩
    · omega
    · rw [e]
      exact a.release_own hk hi (c.trans own.symm)
  · exact Nat.le_refl _

theorem avoid_zero {i : Nat} (hi : i < m) (j : Nat) :
    a.zero i j ≤ a.slot i ∨ a.finish i ≤ a.zero i j := by
  unfold zero
  rcases (a.past_spec i j i).2 with eq | ⟨k,hk,_,eq⟩
  · omega
  · rw [eq]
    exact a.release_avoids hk hi

theorem relaxed : Excess a.extra a.start m n (R*V) := by
  constructor
  · intro i j hi _
    unfold start extra
    by_cases own : a.owner i = j
    · rw [if_pos own,if_pos own]
      exact Nat.le_trans (a.fits_slot hi).1 (a.fits_slot hi).2
    · rw [if_neg own,if_neg own,Nat.add_zero]
      unfold zero
      rcases (a.past_spec i j i).2 with e | ⟨k,hk,_,e⟩
      · omega
      · rw [e]
        exact Nat.le_trans (a.release_bounds (by omega : k < m)).2
          (a.fits_slot (by omega : k < m)).2
  · intro i l j il hl _
    apply Nat.le_trans _ (a.zero_le_start hl j)
    unfold start extra
    by_cases own : a.owner i = j
    · rw [if_pos own, if_pos own]
      exact Nat.le_trans (a.release_bounds (by omega : i < m)).1
        ((a.past_spec l j l).1 i il own)
    · rw [if_neg own, if_neg own, Nat.add_zero]
      unfold zero
      rcases (a.past_spec i j i).2 with e | ⟨k,hk,c,e⟩
      · omega
      · rw [e]
        exact Nat.le_trans (a.release_mono hk il hl)
          ((a.past_spec l j l).1 k (by omega) c)
  · intro i j k hi _ _ diff
    have x := a.avoid_zero hi j
    have y := a.avoid_zero hi k
    unfold finish at x y
    unfold extra start
    split <;> split <;> omega

theorem schedule : Schedule (fun i j => a.extra i j + 1)
    (liftTime a.extra a.start n) m n (R*V+m*n) :=
  lift_schedule a.relaxed

end Plan
end SharpFlow
