import OpenTheorem
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! Real starts and real approximation factors for the concrete square matrix. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction

structure RealSchedule (A : Index → Index → Nat) (T : ℝ) (s : Index → Index → ℝ) : Prop where
  nonnegative : ∀ x y, 0 < A x y → 0 ≤ s x y
  finish : ∀ x y, 0 < A x y → s x y + A x y ≤ T
  separate : ∀ x y u v, 0 < A x y → 0 < A u v → (x = u ∨ y = v) →
    (x ≠ u ∨ y ≠ v) → (s x y + A x y ≤ s u v ∨ s u v + A u v ≤ s x y)

theorem cast_le {x p y : Nat} (h : x + p ≤ y) : (x : ℝ) + p ≤ y := by
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr h

theorem round_le {x y : ℝ} {p : Nat} (hx : 0 ≤ x) (h : x + p ≤ y) :
    ⌊x⌋₊ + p ≤ ⌊y⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact le_trans (add_le_add (Nat.floor_le hx) le_rfl) h

theorem from_integer {A t s} (h : Scheduled A t s) :
    RealSchedule A t (fun x y => (s x y : ℝ)) := by
  refine ⟨fun _ _ _ => Nat.cast_nonneg _,fun _ _ p => cast_le (h.finish _ _ p),?_⟩
  intro x y u v hx hy sh ne
  exact (h.separate x y u v hx hy sh ne).imp cast_le cast_le

theorem to_integer {A t s} (h : RealSchedule A t s) :
    Scheduled A ⌊t⌋₊ (fun x y => ⌊s x y⌋₊) := by
  refine ⟨fun _ _ p => round_le (h.nonnegative _ _ p) (h.finish _ _ p),?_⟩
  intro x y u v hx hy sh ne
  exact (h.separate x y u v hx hy sh ne).imp
    (round_le (h.nonnegative _ _ hx)) (round_le (h.nonnegative _ _ hy))

def RealBest (A : Index → Index → Nat) (t : ℝ) :=
  (∃ s, RealSchedule A t s) ∧ ∀ T s, RealSchedule A T s → t ≤ T

theorem real_best {A t} (positive : 0 < t) (h : Best A t) : RealBest A (t : ℝ) := by
  obtain ⟨⟨s,hs⟩,bound⟩ := h
  refine ⟨⟨_,from_integer hs⟩,?_⟩
  intro T r hr
  have a := bound _ _ (to_integer hr)
  have b : 0 ≤ T := by
    by_cases ht : T ≤ 0
    · have hzero : ⌊T⌋₊ ≤ 0 := Nat.floor_le_of_le (by simpa using ht)
      omega
    · exact le_of_not_ge ht
  exact le_trans (Nat.cast_le.mpr a) (Nat.floor_le b)

variable {m n : Nat} (i j k : Cl n → Var m)

theorem real_reduction :
    Balanced (indices m n) (makeSquare i j k) ∧
    (indices m n).length ≤ 3 * nodeBound m n ∧
    (Sat i j k → RealBest (makeSquare i j k) 6) ∧
    (¬ Sat i j k → RealBest (makeSquare i j k) 8) := by
  refine ⟨balanced i j k,(indices_size m n).2,?_,?_⟩
  · intro h
    simpa using real_best (by decide : 0 < 6) ((built_optimum i j k).1 h)
  · intro h
    simpa using real_best (by decide : 0 < 8) ((built_optimum i j k).2 h)

theorem real_approximation_test {ρ T : ℝ} {s}
    (feasible : RealSchedule (makeSquare i j k) T s)
    (bound : ∀ t, RealBest (makeSquare i j k) t → T ≤ ρ * t)
    (strict : ρ < 4 / 3) : T < 8 ↔ Sat i j k := by
  have both := (real_reduction i j k).2.2
  constructor
  · intro lt
    by_contra unsat
    exact (not_le_of_gt lt) ((both.2 unsat).2 _ _ feasible)
  · intro sat
    have b := bound 6 (both.1 sat)
    linarith

end FlowShop.OpenShop.Global.Assembly.Construction
