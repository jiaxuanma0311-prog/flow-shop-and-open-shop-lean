import UpperRound

namespace CurrentUpper.Greedy
open Finset
noncomputable section

/-- State after processing the first n entries.
    An entry fits at equality, so the partition is the longest-prefix scan. -/
def scan (w : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | n+1 =>
    let old := scan w n
    if old.2 + w n ≤ 1 then (old.1, old.2 + w n)
    else (old.1+1, w n)

/-- Blocks and entries are both numbered from zero. -/
def label (w : ℕ → ℝ) (t : ℕ) : ℕ := (scan w (t+1)).1

theorem next (w : ℕ → ℝ) (_h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (n : ℕ) :
    (scan w n).1 ≤ (scan w (n+1)).1 := by
  rw [scan]
  split <;> simp

theorem mono (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    Monotone (label w) := by
  exact monotone_nat_of_le_succ (fun n => next w h (n+1))

theorem state (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (n : ℕ) :
    0 ≤ (scan w n).2 ∧ (scan w n).2 ≤ 1 ∧
    ((scan w n).1 : ℝ) + (scan w n).2 ≤ 2 * ∑ t ∈ range n, w t := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,sum_range_succ]
    obtain ⟨nonneg,_,paid⟩ := ih
    obtain ⟨lo,hi⟩ := h n
    split
    next fits =>
      exact ⟨add_nonneg nonneg lo,fits,by dsimp; linarith⟩
    next full =>
      refine ⟨lo,hi,?_⟩
      push_cast
      linarith

theorem budget (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (i : ℕ) :
    (label w i : ℝ) ≤ 2 * ∑ t ∈ range (i+1), w t := by
  obtain ⟨nonneg,_,paid⟩ := state w h (i+1)
  exact (le_add_of_nonneg_right nonneg).trans paid

theorem active (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, if label w i = (scan w n).1 then w i else 0) = (scan w n).2 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [sum_range_succ,if_pos (show label w n = (scan w (n+1)).1 from rfl),scan]
    split
    · exact congrArg (fun r => r + w n) ih
    · have z : (∑ i ∈ range n,
          if label w i = (scan w n).1 + 1 then w i else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        have prev : label w i ≤ (scan w n).1 :=
          (monotone_nat_of_le_succ (next w h)) (show i+1 ≤ n from mem_range.mp hi)
        exact if_neg (by omega)
      exact (congrArg (fun r => r + w n) z).trans (zero_add _)

theorem mass (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (b n : ℕ) :
    (∑ i ∈ range n, if label w i = b then w i else 0) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases onBlock : label w n = b
    · subst b
      exact (active w h (n+1)).le.trans (state w h (n+1)).2.1
    · rw [sum_range_succ,if_neg onBlock,add_zero]
      exact ih

end
end CurrentUpper.Greedy
