import Std

namespace SharpFlow
/-- All endpoints are integer ticks in a common fine time unit. -/
structure Cell where
  lo : Nat
  width : Nat
deriving DecidableEq
namespace Cell

def hi (a : Cell) := a.lo + a.width
def proper (a : Cell) := 0 < a.width ∧ a.width ∣ a.lo
def covers (b a : Cell) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
def disjoint (a b : Cell) := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

theorem step {w u v : Nat} (h : u < v) (a : w ∣ u) (b : w ∣ v) :
    u + w ≤ v := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have hij : i < j := Nat.lt_of_mul_lt_mul_left h
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left w hij

theorem ends {a : Cell} (h : a.proper) : a.width ∣ a.hi := Nat.dvd_add h.2 (Nat.dvd_refl _)

theorem nested {a b : Cell} (ha : a.proper) (hb : b.proper)
    (div : a.width ∣ b.width) (meet : ¬ a.disjoint b) : b.covers a := by
  have left := Nat.dvd_trans div hb.2
  have right := Nat.dvd_trans div (ends hb)
  unfold disjoint hi at meet
  constructor
  · by_cases e : a.lo < b.lo
    · have := step e ha.2 left
      omega
    · omega
  · by_cases e : a.hi > b.hi
    · have := step e right (ends ha)
      unfold hi at *
      omega
    · omega

theorem refl (a : Cell) : a.covers a := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem trans {a b c : Cell} (u : a.covers b) (v : b.covers c) : a.covers c :=
  ⟨Nat.le_trans u.1 v.1,Nat.le_trans v.2 u.2⟩

theorem width_le {a b : Cell} (h : a.covers b) : b.width ≤ a.width := by
  unfold covers hi at h
  omega

theorem eq_of_covers {a b : Cell} (h : a.covers b) (w : a.width ≤ b.width) : a = b := by
  cases a; cases b
  simp only [covers,hi] at *
  congr 1 <;> omega

def choose (s w : Nat) : Cell := ⟨((s+w-1)/w)*w,w⟩

theorem fits {s w : Nat} (pos : 0 < w) :
    (choose s w).proper ∧ s ≤ (choose s w).lo ∧ (choose s w).hi ≤ s+2*w := by
  have t := Nat.mod_add_div (s+w-1) w
  rw [Nat.mul_comm w] at t
  have r := Nat.mod_lt (s+w-1) pos
  simp only [choose,proper,hi]
  exact ⟨⟨pos,Nat.dvd_mul_left _ _⟩,by omega,by omega⟩

/-- Use the first three quarters of the grid cell ending at v to pay for
    the pair (level,v). This avoids summing a geometric series. -/
def charged (v w : Nat) : Cell := ⟨4*v-4*w,3*w⟩

theorem charged_end {v w : Nat} (h : w ≤ v) :
    (charged v w).hi = 4*v-w := by simp only [charged,hi]; omega

theorem charged_inside {a : Cell} {w : Nat} (hw : w ≤ a.width) :
    4*a.lo ≤ (charged a.hi w).lo ∧ (charged a.hi w).hi ≤ 4*a.hi := by
  simp only [charged,hi]; omega

theorem different_end {a b : Cell} {w u : Nat} (hw : w ≤ a.width)
    (hu : u ≤ b.width) (d : a.disjoint b) :
    (charged a.hi w).disjoint (charged b.hi u) := by
  obtain ⟨x,y⟩ := charged_inside hw
  obtain ⟨z,t⟩ := charged_inside hu
  unfold disjoint at *
  omega

theorem same_end {v w u : Nat} (hw : w ≤ v) (hu : u ≤ v) (gap : 4*w ≤ u ∨ 4*u ≤ w) :
    (charged v w).disjoint (charged v u) := by
  simp only [disjoint,charged,hi]; omega

end Cell
end SharpFlow
