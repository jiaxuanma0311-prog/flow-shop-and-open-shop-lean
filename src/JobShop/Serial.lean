import Mathlib.Tactic
/-! Section 5, opening upper bound. A linear order lists the jobs consecutively
and each job's operations in the required order. Zero lengths are allowed. -/
namespace JS.Serial
open Finset
noncomputable section
variable {O : Type} [LinearOrder O] [Fintype O] {m : ℕ}

def start (p : O → ℕ) (x : O) := ∑ y ∈ univ.filter (· < x), p y

theorem prior (p : O → ℕ) (x y : O) (h : x < y) :
    start p x + p x ≤ start p y := by
  have z : insert x (univ.filter (· < x)) ⊆ univ.filter (· < y) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · simp [h]
    · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp a).2 h⟩
  have b := sum_le_sum_of_subset (f:=p) z
  rw [sum_insert (by simp),add_comm] at b
  exact b

theorem ends (p : O → ℕ) (x : O) : start p x + p x ≤ ∑ y, p y := by
  have b := sum_le_sum_of_subset (f:=p) (subset_univ (insert x (univ.filter (· < x))))
  rw [sum_insert (by simp),add_comm] at b
  exact b

theorem machine (p : O → ℕ) (s : O → ℝ)
    (nn : ∀ x, 0 ≤ s x) (u : Finset O)
    (dis : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → 0 < p x → 0 < p y →
      s x + p x ≤ s y ∨ s y + p y ≤ s x) (C : ℝ) (hc : 0 ≤ C)
    (done : ∀ x ∈ u, s x + p x ≤ C) :
    (∑ x ∈ u, (p x:ℝ)) ≤ C := by
  induction u using Finset.strongInductionOn generalizing C with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with e|h
    · simpa [e]
    by_cases hz : ∃ x ∈ u, p x = 0
    · obtain ⟨x,hx,z⟩ := hz
      rw [←add_sum_erase _ _ hx,z,Nat.cast_zero,zero_add]
      exact ih _ (erase_ssubset hx) (fun i hi j hj =>
        dis i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) C hc
          (fun i hi => done i (mem_of_mem_erase hi))
    push_neg at hz
    obtain ⟨x,hx,hm⟩ := exists_max_image u s h
    rw [←add_sum_erase _ _ hx,add_comm]
    apply le_trans _ (done x hx)
    exact add_le_add (ih _ (erase_ssubset hx) (fun i hi j hj =>
      dis i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) _ (nn x) (by
        intro y hy
        obtain ⟨ne,b⟩ := mem_erase.mp hy
        rcases dis y b x hx ne (Nat.pos_of_ne_zero (hz y b)) (Nat.pos_of_ne_zero (hz x hx)) with h|h
        · exact h
        have p0 : (0:ℝ) < p x := by exact_mod_cast (Nat.pos_of_ne_zero (hz x hx))
        linarith [hm y b])) le_rfl

theorem m_approx (p : O → ℕ) (onMachine : O → Fin m) (s : O → ℝ)
    (C : ℝ) (hc : 0 ≤ C) (nn : ∀ x, 0 ≤ s x) (done : ∀ x, s x + p x ≤ C)
    (dis : ∀ x y, onMachine x = onMachine y → x ≠ y → 0 < p x → 0 < p y →
      s x + p x ≤ s y ∨ s y + p y ≤ s x) :
    (∀ x y, x < y → start p x + p x ≤ start p y) ∧
    (∀ x, start p x + p x ≤ ∑ y, p y) ∧
    ((∑ y, p y : ℕ):ℝ) ≤ m*C := by
  refine ⟨prior p, ends p,?_⟩
  rw [Nat.cast_sum,← sum_fiberwise univ onMachine]
  apply le_trans (b:=∑ _ : Fin m, C)
  · refine sum_le_sum fun i _ => machine p s nn _ ?_ C hc (fun x _ => done x)
    exact fun x hx y hy => dis x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simp
end
end JS.Serial
