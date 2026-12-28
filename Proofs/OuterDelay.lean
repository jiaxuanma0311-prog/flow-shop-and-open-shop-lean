import OuterWalk
import SharpComplete
import RealTimes
namespace SharpFlow
open FlowShop FlowShop.Compose Finset
open scoped Classical
noncomputable section
namespace Routes

variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z]
variable {m n P : ℕ} {r : Routes m n P}

/-- Lines for an outer alphabet, after the choice of the test.
    Each walk can be found as a job, and the selected lines are
    nonempty and appear in order in the machine list. -/
structure Lines (r : Routes m n P) (step : X → Z → X) where
  first : ℕ → ℕ → ℕ
  last : ℕ → ℕ → ℕ
  letter : ℕ → ℕ → X
  bound : ∀ j, j < n → ∀ i, i < P → first j i ≤ last j i ∧ last j i < m
  next : ∀ j, j < n → ∀ i, i+1 < P → last j i < first j (i+1)
  occurs : ∀ x, Word step P x → ∃ j, j < n ∧ ∀ i, i < P → letter j i = x i

variable {step : X → Z → X}
namespace Lines
variable (b : Lines r step)

/-- The outer window of layer i has endpoints i*D/k and (i+1)*D/k.
    Completion exactly at the right endpoint counts as a traversal. -/
def misses (s : Grid) (D k i : ℕ) : Finset X :=
  univ.filter (fun x => ∀ j, j < n → b.letter j i = x →
    i*D ≤ k*s (b.first j i) j →
    (i+1)*D < k*(s (b.last j i) j+r.matrix (b.last j i) j))

theorem wait_all {s : Grid} {C D k : ℕ} (h : Schedule r.matrix s m n C)
    (mix : Walk.Mixing (Walk.transition step) (1/32))
    (blocked : ∀ i, i < P → 1/4 ≤ freq (b.misses s D k i)) :
    P*D < k*C := by
  obtain ⟨x,walk,hits⟩ := hit step mix _ r.hp blocked
  obtain ⟨j,hj,same⟩ := b.occurs x walk
  have late (i : ℕ) (hi : i < P) :
      (i+1)*D < k*(s (b.last j i) j+r.matrix (b.last j i) j) := by
    apply (mem_filter.mp (hits i hi)).2 j hj (same i hi)
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := (mem_filter.mp (hits i (by omega))).2 j hj (same i (by omega)) (ih (by omega))
      have p := b.bound j hj (i+1) hi
      have f := h.route _ _ _ (b.next j hj i hi) (p.1.trans_lt p.2) hj
      exact prev.le.trans (Nat.mul_le_mul_left _ f)
  have last : P-1 < P := by have := r.hp; omega
  have l := (late _ last).trans_le
    (Nat.mul_le_mul_left k (h.cap _ _ (b.bound j hj _ last).2 hj))
  rwa [Nat.sub_add_cancel r.hp] at l

theorem real_wait {s : ℕ → ℕ → ℝ} {C : ℝ} {D k : ℕ}
    (h : RealTimes.Rectangular r.matrix s m n C) (hc : 0 ≤ C)
    (mix : Walk.Mixing (Walk.transition step) (1/32))
    (blocked : ∀ i, i < P → 1/4 ≤ freq (b.misses (fun t j => ⌊s t j⌋₊) D k i)) :
    (P:ℝ)*D < k*C := by
  have w := b.wait_all (RealTimes.integral h) mix blocked
  have z : (P:ℝ)*D < (k:ℝ)*⌊C⌋₊ := by exact_mod_cast w
  exact z.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _))

theorem threshold {s : Grid} {C p d : ℕ} (h : Schedule r.matrix s m n C)
    (mix : Walk.Mixing (Walk.transition step) (1/32)) (big : 512 ≤ P)
    (blocked : ∀ i, i < P → 1/4 ≤ freq
      (b.misses s (p*(P/256)^2*volume m n P) (4*d) i)) :
    p * P^3 * volume m n P < (4*d*512^2)*C := by
  have w := b.wait_all h mix blocked
  have le : P ≤ 512*(P/256) := by omega
  calc
    _ = P*(p*P^2*volume m n P) := by ring
    _ ≤ P*(p*(512*(P/256))^2*volume m n P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))
    _ = 512^2 * (P*(p*(P/256)^2*volume m n P)) := by ring
    _ < 512^2 * (4*d*C) := Nat.mul_lt_mul_of_pos_left w (by decide)
    _ = _ := by ring

end Lines
end Routes
end
end SharpFlow
