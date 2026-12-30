import RouteSlice
import WalkSound

namespace SharpFlow.Choices
open FlowShop FlowShop.Compose Window
noncomputable section
variable {n P : ℕ} (a : Choices n P) (all : a.fullSpectrum)

theorem monotone {j i k t i' k' t' : ℕ}
    (hj : j < n) (hi : i < P) (hk : k < P)
    (ht : t < lengthAt P (a.exp j i k)) (hi' : i' < P) (hk' : k' < P)
    (ht' : t' < lengthAt P (a.exp j i' k'))
    (earlier : i < i' ∨ i = i' ∧ (k < k' ∨ k = k' ∧ t < t')) :
    a.atMachine j i k t < a.atMachine j i' k' t' := by
  obtain ⟨x,l⟩ := a.atMachine_ok hj hi hk ht
  obtain ⟨y,r⟩ := a.atMachine_ok hj hi' hk' ht'
  by_contra! rev
  rcases rev.eq_or_lt with h|h
  · rw [h,l] at r
    simp only [Visit.mk.injEq] at r
    omega
  have z := a.route (a.get y).1 (a.get x).1 ((a.order y x).mpr h) (by rw [l,r])
  rw [l,r] at z
  dsimp only at z
  omega

def tail (j i k : ℕ) := lengthAt P (a.exp j i k)-1

theorem tail_lt (j i k : ℕ) : a.tail j i k < lengthAt P (a.exp j i k) :=
  Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

def start (s : Grid) (D j i k : ℕ) := D*s (a.atMachine j i k 0) j
def stop (s : Grid) (D j i k : ℕ) :=
  let m := a.atMachine j i k (a.tail j i k)
  D*(s m j+(a.routes all).matrix m j)

variable {s : Grid} {C D : ℕ}
  (run : Schedule (a.routes all).matrix s a.count n C)

include run in
theorem advance {j i k i' k' : ℕ} (hj : j < n) (hi : i < P) (hk : k < P)
    (hi' : i' < P) (hk' : k' < P) (earlier : i < i' ∨ i = i' ∧ k < k') :
    a.stop all s D j i k ≤ a.start s D j i' k' := by
  have h0 : 0 < lengthAt P (a.exp j i' k') := Nat.pow_pos (by decide)
  have lt := a.monotone hj hi hk (a.tail_lt j i k) hi' hk' h0 (by omega)
  exact Nat.mul_le_mul_left _ (run.route _ _ _ lt (a.atMachine_ok hj hi' hk' h0).1 hj)

include run in
theorem inside {j i k t : ℕ} (hj : j < n) (hi : i < P) (hk : k < P)
    (ht : t < lengthAt P (a.exp j i k)) :
    let m := a.atMachine j i k t
    a.start s D j i k ≤ D*s m j ∧
    D*(s m j+(a.routes all).matrix m j) ≤ a.stop all s D j i k := by
  have h0 : 0 < lengthAt P (a.exp j i k) := Nat.pow_pos (by decide)
  have ht' := a.tail_lt j i k
  constructor
  · by_cases e : t = 0
    · subst t; exact le_rfl
    have lt := a.monotone hj hi hk h0 hi hk ht (by omega)
    exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans
      (run.route _ _ _ lt (a.atMachine_ok hj hi hk ht).1 hj))
  · rcases (show t ≤ a.tail j i k from Nat.le_sub_one_of_lt ht).eq_or_lt with e|h
    · rw [e]; exact le_rfl
    have lt := a.monotone hj hi hk ht hi hk ht' (by omega)
    exact Nat.mul_le_mul_left _ ((run.route _ _ _ lt (a.atMachine_ok hj hi hk ht').1 hj).trans
      (Nat.le_add_right _ _))

include run in
theorem duration {j i k : ℕ} (hd : 0 < D) (hj : j < n) (hi : i < P) (hk : k < P) :
    a.start s D j i k < a.stop all s D j i k := by
  have ht : 0 < lengthAt P (a.exp j i k) := Nat.pow_pos (by decide)
  have ok := (a.atMachine_ok hj hi hk ht).1
  have pos := ((a.routes all).restricted _ ok).2 j
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_add_of_pos_right pos.1) hd) (a.inside all run hj hi hk ht).2

variable {t : ℕ} {X Z : Type} (a' : Choices n (t+1)) (all' : a'.fullSpectrum)

/-- A job fitting one layer gives an actual pair of times at each
    inner position. The two endpoints bookend its private operations. -/
theorem traverse {W L j i : ℕ} (hd : 0 < D)
    (run' : Schedule (a'.routes all').matrix s a'.count n C)
    (hj : j < n) (hi : i < t+1) (inner : X → Z → X) (u : Paths X Z t)
    (pass : ℕ → ℕ → X → Bool)
    (witness : ∀ k, k < t+1 → ∀ w, w < W →
      a'.within all' s j i k D (i*(W*L)+w*L) L →
      pass k w (Inner.letter inner t u.1 u.2 k) = true)
    (lo : i*(W*L) ≤ a'.start s D j i 0)
    (hiEnd : a'.stop all' s D j i t ≤ (i+1)*(W*L)) :
    Inner.Traversed inner W L pass u := by
  let A := a'.start s D j i
  let B := a'.stop all' s D j i
  let base := i*(W*L)
  have pos (k) (hk : k < t+1) : A k < B k := a'.duration all' run' hd hj hi hk
  have inc (k l) (h : k < l) (hl : l < t+1) : B k ≤ A l :=
    a'.advance all' run' hj hi (h.trans hl) hi hl (Or.inr ⟨rfl,h⟩)
  have startOK (k) (hk : k < t+1) : base ≤ A k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact lo
    exact lo.trans ((pos 0 (by omega)).le.trans (inc 0 k h hk))
  have endOK (k) (hk : k < t+1) : B k ≤ base + W*L := by
    rw [Nat.succ_mul] at hiEnd
    rcases (show k ≤ t by omega).eq_or_lt with rfl|h
    · exact hiEnd
    exact (inc k t h (by omega)).trans ((pos t (by omega)).le.trans hiEnd)
  refine ⟨fun k => A k-base,fun k => B k-base,?_,?_,?_⟩
  · intro k hk
    have := pos k hk
    have := startOK k hk
    have := endOK k hk
    dsimp only
    omega
  · intro k l h hl
    exact Nat.sub_le_sub_right (inc k l h hl) _
  · intro k hk w hw l r
    dsimp only at l r
    rw [Nat.succ_mul] at r
    have := startOK k hk
    apply witness k hk w hw
    intro b hb
    have z := a'.inside all' (D:=D) run' hj hi hk hb
    refine ⟨le_trans ?_ z.1,z.2.trans ?_⟩
    · change base+w*L ≤ A k
      omega
    · change B k ≤ base+w*L+L
      omega

end
end SharpFlow.Choices

