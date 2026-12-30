import Time
import PositiveTime
import Compose
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! Ordinary real-time instances of the scheduling clocks. -/
namespace FlowShop.RealTimes
open FlowShop.Balance FlowShop.Time

def clock : Clock ℝ where
  tick n := (n:ℝ)
  add t p := t + p
  trans := le_trans
  embed := fun _ _ => Nat.cast_le
  advance := by
    intro i x p h
    rw [Nat.cast_add]
    exact add_le_add_right h _

theorem strict_lower {p : Matrix} {s : ℕ → ℕ → ℝ} {m d Q : ℕ} {C : ℝ}
    (hard : ∀ n, 16*n ≤ d*Q → ¬ Sched p m n)
    (sched : Timed clock p s m C) : (d:ℝ)*Q < 16*C := by
  have b : ((d*Q / 16 + 1 : ℕ) : ℝ) ≤ C := no_short clock hard sched
  have lt : d*Q < 16*(d*Q / 16+1) := by omega
  have u : ((d*Q:ℕ):ℝ) < ((16*(d*Q / 16+1):ℕ):ℝ) := Nat.cast_lt.mpr lt
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at u
  linarith

theorem positive_integral {α : Type} {m W D : ℕ}
    (s : FlowPositive.Timing.Raw clock α m W D) :
    ∃ t : FlowPositive.Bridge.Schedule α m W D, t.proc = s.proc ∧
    ∀ j i, i < m → (t.start j i : ℝ) ≤ s.start j i :=
  FlowPositive.Timing.integral clock s

structure Rectangular (p : Matrix) (s : ℕ → ℕ → ℝ) (m n : ℕ) (C : ℝ) : Prop where
  nonneg : ∀ i j, i < m → j < n → 0 ≤ s i j
  cap : ∀ i j, i < m → j < n → s i j + p i j ≤ C
  route : ∀ i k j, i < k → k < m → j < n → s i j + p i j ≤ s k j
  mutex : ∀ i j k, i < m → j < k → k < n → 0 < p i j → 0 < p i k →
    s i j + p i j ≤ s i k ∨ s i k + p i k ≤ s i j

theorem floor_step {x y : ℝ} {p : ℕ} (pos : 0 ≤ x) (done : x+p ≤ y) :
    ⌊x⌋₊ + p ≤ ⌊y⌋₊ := by
  rw [← Nat.floor_add_natCast pos p]
  exact Nat.floor_mono done

theorem integral {p : Matrix} {s : ℕ → ℕ → ℝ} {m n : ℕ} {C : ℝ}
    (t : Rectangular p s m n C) :
    Compose.Schedule p (fun i j => ⌊s i j⌋₊) m n ⌊C⌋₊ := by
  refine ⟨fun i j hi hj => floor_step (t.nonneg i j hi hj) (t.cap i j hi hj),?_,?_⟩
  · intro i k j hik hk hj
    exact floor_step (t.nonneg i j (by omega) hj) (t.route i k j hik hk hj)
  · intro i j k hi hj hk hp hq
    exact (t.mutex i j k hi hj hk hp hq).imp
      (floor_step (t.nonneg i j hi (by omega))) (floor_step (t.nonneg i k hi hk))

theorem transfer {p : Matrix} {s : ℕ → ℕ → ℝ} {m n N : ℕ} {C : ℝ}
    (B : Compose.Phases p m n N) {L f : ℕ}
    (maximal : (∃ i, i < m ∧ row p n i = L) ∨ (∃ j, j < n ∧ col p m j = L))
    (bound : total B.len N ≤ f * L) (t : Rectangular p s m n C) (hc : 0 ≤ C) :
    (total B.len N : ℝ) ≤ (f:ℝ)*C := by
  have u := (Compose.compare B maximal bound (integral t)).2
  have v : (total B.len N : ℝ) ≤ ((f*⌊C⌋₊ : ℕ):ℝ) := Nat.cast_le.mpr u
  rw [Nat.cast_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg f))

end FlowShop.RealTimes
