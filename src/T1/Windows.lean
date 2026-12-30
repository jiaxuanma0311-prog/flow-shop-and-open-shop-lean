import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace FinalT1
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

/-- x is measured in units of the selected nominal length. -/
def mass (c : ι → ℝ) (x : ι → ℤ) (l r : ℤ) : ℝ :=
  ∑ i, if l ≤ x i ∧ x i < r then c i else 0

theorem splitMass (c : ι → ℝ) (x : ι → ℤ) {l m r : ℤ}
    (a : l ≤ m) (b : m ≤ r) :
    mass c x l r = mass c x l m + mass c x m r := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem massEmpty (c : ι → ℝ) (x : ι → ℤ) (l : ℤ) : mass c x l l = 0 := by
  apply sum_eq_zero
  intro i _
  split <;> first | rfl | omega

def CellBound (c : ι → ℝ) (x : ι → ℤ) (d : ℕ) (b : ℝ) :=
  ∀ e ≤ d, ∀ a : ℤ, |mass c x (a*2^e) ((a+1)*2^e)| ≤ b

theorem oneCell {c : ι → ℝ} {x : ι → ℤ} {d : ℕ} {b : ℝ}
    (h : CellBound c x d b) (hb : 0 ≤ b)
    {l r : ℤ} (hl : l ≤ r) (hr : r ≤ l+1) :
    |mass c x l r| ≤ b := by
  rcases show r = l ∨ r = l+1 by omega with h0|h1
  · rw [h0, massEmpty, abs_zero]; exact hb
  · simpa [h1] using h 0 (Nat.zero_le _) l

theorem coarsen (c : ι → ℝ) (x : ι → ℤ) (l r : ℤ) :
    mass c (fun i => x i / 2) l r = mass c x (l*2) (r*2) := by
  unfold mass
  apply sum_congr rfl
  intro i _
  simp only [Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 2),
    Int.ediv_lt_iff_lt_mul (by decide : (0:ℤ) < 2)]

theorem dyadic {d : ℕ} {c : ι → ℝ} {x : ι → ℤ} {b : ℝ}
    (h : CellBound c x d b) (hb : 0 ≤ b)
    {l r : ℤ} (hl : l ≤ r) (hr : r-l ≤ 2^d) :
    |mass c x l r| ≤ 2*((d:ℝ)+1)*b := by
  induction d generalizing x l r with
  | zero =>
    rw [pow_zero] at hr
    have b0 := oneCell h hb hl (by omega)
    push_cast
    linarith
  | succ d ih =>
    by_cases empty : l = r
    · rw [empty, massEmpty, abs_zero]; positivity
    let a := (l+1)/2
    let z := r/2
    have le : a ≤ z := by dsimp [a,z]; omega
    have left : l ≤ a*2 := by dsimp [a]; omega
    have right : z*2 ≤ r := by dsimp [z]; omega
    have sa := oneCell h hb left (by dsimp [a]; omega)
    have sz := oneCell h hb right (by dsimp [z]; omega)
    have hc : CellBound c (fun i => x i / 2) d b := by
      intro e he t
      rw [coarsen, mul_assoc, mul_assoc (t+1), ← pow_succ]
      exact h (e+1) (Nat.succ_le_succ he) _
    have wd : z-a ≤ 2^d := by
      rw [pow_succ] at hr
      omega
    have mid := ih hc le wd
    rw [coarsen] at mid
    rw [splitMass c x left (by omega : a*2 ≤ r),
        splitMass c x (show a*2 ≤ z*2 by omega) right]
    apply le_trans (abs_add_le _ _)
    apply le_trans (add_le_add sa (le_trans (abs_add_le _ _) (add_le_add mid sz)))
    push_cast
    exact le_of_eq (by ring)

def signed (c : ι → ℝ) (m : ι → Bool) (i : ι) : ℝ :=
  if m i then c i else -c i

def shift (x : ι → ℤ) (m : ι → Bool) (h : ℤ) (i : ι) : ℤ :=
  x i + if m i then h else 0

theorem shift_sum (c : ι → ℝ) (x : ι → ℤ) (m : ι → Bool)
    {h : ℤ} (hh : 0 ≤ h) (a : ℤ) :
    2 * mass c (shift x m h) a (a+h) =
    mass c x (a-h) (a+h) + mass (signed c m) x (a-h) a -
      mass (signed c m) x a (a+h) := by
  unfold mass
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases test : m i <;>
    simp only [signed, shift, test, Bool.false_eq_true, if_false, if_true, add_zero]
  all_goals split_ifs <;> first | omega | ring

/-- Exact tail potential, avoiding any infinite series in the Lean proof. -/
def ceilingMass (d : ℕ) : ℝ :=
  2^d + 396 * (6*(d:ℝ)+36) * (5/3:ℝ)^d

theorem ceiling_step (d : ℕ) :
    ceilingMass (d+1) + 4*((d:ℝ)+1)*(198*(5/3:ℝ)^d) = 2*ceilingMass d := by
  unfold ceilingMass
  rw [pow_succ, pow_succ]
  push_cast
  ring

def Fits (c : ι → ℝ) (x : ι → ℤ) (d : ℕ) :=
  ∀ a : ℤ, mass c x a (a+2^d) ≤ ceilingMass d

theorem fits_step {c : ι → ℝ} {x : ι → ℤ} {m : ι → Bool} {d : ℕ}
    (h : Fits c x (d+1)) (r : CellBound (signed c m) x d (198*(5/3:ℝ)^d)) :
    Fits c (shift x m (2^d)) d := by
  intro a
  have nonneg : 0 ≤ 198*(5/3:ℝ)^d := by positivity
  have pos : 0 ≤ (2:ℤ)^d := by positivity
  have left := (abs_le.mp (dyadic r nonneg
    (show a-2^d ≤ a by omega) (by omega))).2
  have right := (abs_le.mp (dyadic r nonneg
    (show a ≤ a+2^d by omega) (by omega))).1
  have old := h (a-2^d)
  rw [pow_succ,show a-2^d + 2^d*2 = a+2^d by omega] at old
  have move := shift_sum c x m pos a
  linarith [ceiling_step d]

theorem initial_fits {c : ι → ℝ} (x : ι → ℤ) {d : ℕ}
    (nonneg : ∀ i, 0 ≤ c i) (total : ∑ i, c i ≤ 2^d) : Fits c x d := by
  intro a
  have bd : mass c x a (a+2^d) ≤ ∑ i, c i := by
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact nonneg _
  exact bd.trans (total.trans (le_add_of_nonneg_right (by positivity)))

/-- One round per relative exponent d, descending from n-1 to zero. -/
theorem all_steps {c : ι → ℝ} {x : ℕ → ι → ℤ} {m : ℕ → ι → Bool} (n : ℕ)
    (nonneg : ∀ i, 0 ≤ c i) (total : ∑ i, c i ≤ 2^n)
    (r : ∀ d < n, CellBound (signed c (m d)) (x (d+1)) d (198*(5/3:ℝ)^d))
    (link : ∀ d < n, x d = shift (x (d+1)) (m d) (2^d)) :
    ∀ d ≤ n, Fits c (x d) d := by
  intro d hd
  induction hd using Nat.decreasingInduction with
  | self => exact initial_fits _ nonneg total
  | of_succ d h ih =>
    rw [link _ h]
    exact fits_step ih (r _ h)

theorem batch_mass {c : ι → ℝ} {x : ℕ → ι → ℤ} {m : ℕ → ι → Bool} (n : ℕ)
    (nonneg : ∀ i, 0 ≤ c i) (total : ∑ i, c i ≤ 2^n)
    (r : ∀ d < n, CellBound (signed c (m d)) (x (d+1)) d (198*(5/3:ℝ)^d))
    (link : ∀ d < n, x d = shift (x (d+1)) (m d) (2^d)) (z : ℤ) :
    (∑ i, if x 0 i = z then c i else 0) ≤ 14257 := by
  have b := all_steps n nonneg total r link 0 (Nat.zero_le _) z
  have eq : (∑ i, if x 0 i = z then c i else 0) = mass c (x 0) z (z+2^0) := by
    unfold mass
    rw [pow_zero]
    apply sum_congr rfl
    intro i _
    split_ifs <;> first | rfl | omega
  rw [eq]
  exact b.trans_eq (by norm_num [ceilingMass])

/-- Positions in the proof are divided by p before applying the window lemmas. -/
theorem scale_cell (v : ι → ℝ) (x : ι → ℤ)
    {p : ℤ} (hp : 0 < p) (a : ℤ) (e : ℕ) :
    mass v (fun i => x i / p) (a*2^e) ((a+1)*2^e) =
    mass v x (a*(2^e*p)) ((a+1)*(2^e*p)) := by
  unfold mass
  apply sum_congr rfl
  intro i _
  simp only [Int.le_ediv_iff_mul_le hp, Int.ediv_lt_iff_lt_mul hp, mul_assoc]

def SignedRows (c : ι → ℝ) (x : ι → ℤ) (m : ι → Bool) (p : ℤ) (d : ℕ) :=
  ∀ e ≤ d, ∀ a : ℤ, |(3/5:ℝ)^d *
    mass (signed c m) x (a*(2^e*p)) ((a+1)*(2^e*p))| ≤ 198

theorem rows_to_bound {c : ι → ℝ} {x : ι → ℤ} {m : ι → Bool}
    {p : ℤ} (hp : 0 < p) {d : ℕ} (s : SignedRows c x m p d) :
    CellBound (signed c m) (fun i => x i / p) d (198*(5/3:ℝ)^d) := by
  intro e he a
  rw [scale_cell _ _ hp]
  have r := s e he a
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3/5:ℝ)^d)] at r
  have h := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (5/3:ℝ)^d)
  rw [mul_comm ((3/5:ℝ)^d),mul_assoc,←mul_pow] at h
  norm_num at h
  exact h

omit [Fintype ι] in
theorem scale_move {x y : ι → ℤ} {m : ι → Bool}
    {p : ℤ} (hp : 0 < p) {d : ℕ}
    (move : y = shift x m (2^d*p)) :
    (fun i => y i / p) = shift (fun i => x i / p) m (2^d) := by
  subst y
  funext i
  cases h : m i <;> simp only [shift, h, Bool.false_eq_true, if_false, if_true, add_zero]
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt hp)]

/-- A direct implication from the signed dyadic rows and the actual integer shifts
    to the coefficient bound in a frozen batch. -/
theorem row_to_batch {c : ι → ℝ} {x : ℕ → ι → ℤ} {m : ℕ → ι → Bool} {p : ℤ}
    (hp : 0 < p) (n : ℕ) (nonneg : ∀ i, 0 ≤ c i) (total : ∑ i, c i ≤ 2^n)
    (s : ∀ d < n, SignedRows c (x (d+1)) (m d) p d)
    (move : ∀ d < n, x d = shift (x (d+1)) (m d) (2^d*p)) (z : ℤ) :
    (∑ i, if x 0 i / p = z then c i else 0) ≤ 14257 :=
  batch_mass (x := fun d i => x d i / p) (m := m) n nonneg total
    (fun d h => rows_to_bound hp (s d h)) (fun d h => scale_move hp (move d h)) z

end
end FinalT1

