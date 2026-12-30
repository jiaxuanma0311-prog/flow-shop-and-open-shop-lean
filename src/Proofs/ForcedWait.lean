import SharpMatrix
import WindowCapacity

namespace SharpFlow
open FlowShop.Compose Finset
open scoped Classical
noncomputable section
namespace Window
variable {m n P J T C : ℕ} {s : Grid} {a : Window J T} {r : Routes m n P}

/-- In doubled ticks there are 2D ticks per time unit, with a common
    origin. All events are private machines on the same subline. -/
structure OnSchedule (a : Window J T) (r : Routes m n P) (s : Grid) (C : ℕ) where
  D : ℕ
  base : ℕ
  posD : 0 < D
  schedule : Schedule r.matrix s m n C
  event : ∀ i ∈ a.events, i < m ∧
    a.time i + base = 2*D*s i (r.owner i) ∧
    a.width i = D*((n*m+1)*4^r.exponent i)
  position : ∀ i ∈ a.events, ∀ k ∈ a.events, a.pos i < a.pos k → i < k
  level : ∀ i ∈ a.events, ∀ k ∈ a.events, a.pos i = a.pos k → a.width i < a.width k → i < k

namespace OnSchedule
variable (u : OnSchedule a r s C)

theorem finished {i : ℕ} (hi : i ∈ a.events) :
    (a.cell i).hi + u.base < 2*u.D*(s i (r.owner i)+r.matrix i (r.owner i)) := by
  obtain ⟨_,e,w⟩ := u.event i hi
  have b := (a.inside hi).2.2.1
  rw [Routes.matrix,if_pos rfl,work,mul_add,← e,mul_add,mul_one, mul_assoc 2 u.D,← w]
  have := u.posD
  omega

theorem obstruct (u : OnSchedule a r s C) {i k : ℕ} (hi : i ∈ a.events) (hk : k ∈ a.events)
    (ik : i < k) (inc : (a.cell k).covers (a.cell i)) :
    s k (r.owner k) + r.matrix k (r.owner k) ≤ s k (r.owner i) := by
  obtain ⟨mi,_,_⟩ := u.event i hi
  obtain ⟨mk,tk,_⟩ := u.event k hk
  have ji := (r.valid i mi).1
  have jk := (r.valid k mk).1
  have jpos := (r.restricted k mk).2
  have hit : s k (r.owner k) < s k (r.owner i) := by
    have left : a.time k ≤ (a.cell i).hi := ((a.inside hk).2.1.trans inc.1).trans
      (Nat.le_add_right _ _)
    have v := u.finished hi
    have z := Nat.mul_le_mul_left (2*u.D) (u.schedule.route i k (r.owner i) ik mk ji)
    exact Nat.lt_of_mul_lt_mul_left (show 2*u.D*s k (r.owner k) < 2*u.D*s k (r.owner i) by omega)
  rcases lt_trichotomy (r.owner i) (r.owner k) with lt | e | gt
  · have := u.schedule.mutex k _ _ mk lt jk (jpos _).1 (jpos _).1
    omega
  · rw [e] at hit
    omega
  · have := u.schedule.mutex k _ _ mk gt ji (jpos _).1 (jpos _).1
    omega

/-- Once a job has a later event, its start is strictly past the chosen
    endpoint even if some other operation ends at the right boundary. -/
theorem delayed (u : OnSchedule a r s C) {i j : ℕ} (hi : i ∈ a.events)
    (hj : j ∈ a.events) (same : r.owner i = r.owner j) (later : a.pos i < a.pos j) :
    a.endpoint i < a.time j := by
  obtain ⟨hk,pos,inc,_⟩ := a.isTop hi
  obtain ⟨mj,tj,_⟩ := u.event j hj
  have valid := (r.valid j mj).1
  have route (k : ℕ) (hk' : k ∈ a.events) (pk : a.pos k = a.pos i) :
      2*u.D*(s k (r.owner i)+r.matrix k (r.owner i)) ≤ a.time j+u.base := by
    have kj := u.position k hk' j hj (by omega)
    rw [tj,same]
    exact Nat.mul_le_mul_left _ (u.schedule.route _ _ _ kj mj valid)
  unfold endpoint
  by_cases le : a.width (a.top i) ≤ a.width i
  · rw [Cell.eq_of_covers inc le]
    have h := (u.finished hi).trans_le (route i hi rfl)
    omega
  · have t := u.level i hi _ hk pos.symm (by omega)
    have wait := u.obstruct hi hk t inc
    have z := Nat.mul_le_mul_left (2*u.D) (wait.trans
      (Nat.le_add_right _ (r.matrix (a.top i) (r.owner i))))
    have h := (u.finished hk).trans_le (z.trans (route _ hk pos))
    omega

theorem increasing (u : OnSchedule a r s C) {i j : ℕ} (hi : i ∈ a.events)
    (hj : j ∈ a.events) (same : r.owner i = r.owner j)
    (later : a.pos i < a.pos j) (level : a.width i = a.width j) :
    a.endpoint i / a.width i < a.endpoint j / a.width j := by
  have x := u.delayed hi hj same later
  obtain ⟨p,_,_⟩ := a.endpoint_ok hi
  obtain ⟨q,t,_⟩ := a.endpoint_ok hj
  rw [level] at p ⊢
  exact Nat.lt_of_mul_lt_mul_right (show
    a.endpoint i/a.width j*a.width j < a.endpoint j/a.width j*a.width j by
    rw [Nat.div_mul_cancel p,Nat.div_mul_cancel q]; omega)
end OnSchedule

theorem table_shape {w : ℕ} {z : ℕ × ℕ} (hz : z ∈ a.table w) :
    z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ T / w := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  obtain ⟨mem,eq⟩ := mem_filter.mp hl
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  obtain ⟨p,q,_⟩ := a.bounds i hi
  obtain ⟨_,t,b⟩ := a.endpoint_ok hi
  change a.width i = w at eq
  subst w
  exact ⟨p,Nat.div_pos (by change a.width i ≤ a.endpoint i; omega) q,
    Nat.div_le_div_right b⟩
end Window
end
end SharpFlow
