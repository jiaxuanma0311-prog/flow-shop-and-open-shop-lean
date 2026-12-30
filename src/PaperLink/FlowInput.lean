import PaperLink.Acyclic
import PaperLink.Flow

/-! A full flow shop as an acyclic job-shop input. Each machine contributes
one row of n visits, with no filtering by processing time. -/

namespace PaperLink.Flow

open ShopModel FlowShop.Balance FlowShop.RealTimes

variable {m n : ℕ}

/-- Zero-based index of the operation of job j on machine i. -/
def cell (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h⟩

theorem cell_val (i : Fin m) (j : Fin n) :
    (cell i j).val = i.val * n + j.val := rfl

@[simp] theorem divNat_cell (i : Fin m) (j : Fin n) : (cell i j).divNat = i := by
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
    Nat.add_zero]

@[simp] theorem modNat_cell (i : Fin m) (j : Fin n) : (cell i j).modNat = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem cell_divNat_modNat (a : Fin (m * n)) :
    cell a.divNat a.modNat = a := by
  apply Fin.ext
  change a.val / n * n + a.val % n = a.val
  rw [Nat.mul_comm, Nat.div_add_mod]

def cellEquiv : Fin m × Fin n ≃ Fin (m * n) where
  toFun a := cell a.1 a.2
  invFun a := (a.divNat, a.modNat)
  left_inv _ := Prod.ext (divNat_cell _ _) (modNat_cell _ _)
  right_inv := cell_divNat_modNat

/-- The order of visits to a fixed job is precisely the machine order. -/
theorem cell_lt_cell (i k : Fin m) (j : Fin n) :
    cell i j < cell k j ↔ i < k := by
  rw [Fin.lt_def, cell_val, cell_val, Nat.add_lt_add_iff_right,
    Nat.mul_lt_mul_right (Nat.zero_lt_of_lt j.isLt), Fin.lt_def]

variable (p : Matrix) (hm : 2 ≤ m) (hn : 1 ≤ n)

/-- All m*n visits, including zero-length visits, in the input format
of the acyclic job-shop algorithm. -/
def input : FinalT1.Shop where
  n := n
  m := m
  N := m * n
  hn := hn
  hm := hm
  job a := a.modNat.val
  mac a := a.divNat.val
  p a := p a.divNat.val a.modNat.val
  hj a := a.modNat.isLt
  hi a := a.divNat.isLt
  uniq a b hj hi := by
    have h₁ : a.divNat = b.divNat := Fin.ext hi
    have h₂ : a.modNat = b.modNat := Fin.ext hj
    exact cellEquiv.symm.injective (Prod.ext h₁ h₂)

@[simp] theorem input_job_cell (i : Fin m) (j : Fin n) :
    (input p hm hn).job (cell i j) = j.val := by
  change (cell i j).modNat.val = j.val
  rw [modNat_cell]

@[simp] theorem input_mac_cell (i : Fin m) (j : Fin n) :
    (input p hm hn).mac (cell i j) = i.val := by
  change (cell i j).divNat.val = i.val
  rw [divNat_cell]

@[simp] theorem input_p_cell (i : Fin m) (j : Fin n) :
    (input p hm hn).p (cell i j) = p i.val j.val := by
  change p (cell i j).divNat.val (cell i j).modNat.val = _
  rw [divNat_cell, modNat_cell]

theorem input_unique_cell (i : Fin m) (j : Fin n) :
    ∃! a : Fin (m * n), (input p hm hn).mac a = i.val ∧ (input p hm hn).job a = j.val := by
  refine ⟨cell i j, ⟨input_mac_cell p hm hn i j, input_job_cell p hm hn i j⟩, ?_⟩
  intro a ha
  exact (input p hm hn).uniq _ _ (ha.2.trans (input_job_cell p hm hn i j).symm)
    (ha.1.trans (input_mac_cell p hm hn i j).symm)

theorem input_before_cell (i k : Fin m) (j l : Fin n) :
    (input p hm hn).toRouted.before (cell i j) (cell k l) ↔ j = l ∧ i < k := by
  rw [FinalT1.Shop.toRouted_before, input_job_cell, input_job_cell, Fin.val_inj, and_comm]
  by_cases he : j = l
  · subst l
    rw [cell_lt_cell]
  · simp only [he, false_and]

theorem input_conflict_cell (i k : Fin m) (j l : Fin n) :
    (input p hm hn).toRouted.conflict (cell i j) (cell k l) ↔
      (i, j) ≠ (k, l) ∧ (i = k ∨ j = l) := by
  rw [FinalT1.Shop.toRouted_conflict, input_job_cell, input_job_cell,
    input_mac_cell, input_mac_cell, Fin.val_inj, Fin.val_inj, or_comm]
  have h : cellEquiv (i, j) = cellEquiv (k, l) ↔ (i, j) = (k, l) := cellEquiv.injective.eq_iff
  exact and_congr (not_congr h) Iff.rfl

private theorem reindex {α β : Type} (e : α ≃ β) (t : β → ℕ)
    (r c : β → β → Prop) (y : β → ℝ) (C : ℝ) :
    Feasible t r c y C ↔ Feasible (fun a => t (e a))
      (fun a b => r (e a) (e b)) (fun a b => c (e a) (e b)) (fun a => y (e a)) C := by
  constructor
  · intro h
    exact ⟨h.nonneg, fun a => h.times (e a), fun a b => h.route (e a) (e b),
      fun a b => h.separated (e a) (e b)⟩
  · intro h
    refine ⟨h.nonneg, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨a, rfl⟩ := e.surjective i
      exact h.times a
    · intro i j
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      exact h.route a b
    · intro i j
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      exact h.separated a b

/-- The list and the matrix impose identical constraints after reindexing. -/
theorem input_feasible_iff_grid (y : Fin (m * n) → ℝ) (C : ℝ) :
    (input p hm hn).Feasible y C ↔
      Feasible (routed p m n).time (routed p m n).before (routed p m n).conflict
        (fun a => y (cell a.1 a.2)) C := by
  let x := (input p hm hn).toRouted
  let e : Fin m × Fin n ≃ Fin (m * n) := cellEquiv
  have ht : (fun a => x.time (e a)) = (routed p m n).time := by
    funext a
    exact input_p_cell p hm hn a.1 a.2
  have hb : (fun a b => x.before (e a) (e b)) = (routed p m n).before := by
    funext a b
    exact propext (input_before_cell p hm hn a.1 b.1 a.2 b.2)
  have hc : (fun a b => x.conflict (e a) (e b)) = (routed p m n).conflict := by
    funext a b
    exact propext (input_conflict_cell p hm hn a.1 b.1 a.2 b.2)
  rw [FinalT1.Shop.feasible_iff, reindex e, ht, hb, hc]
  rfl

/-- The list of starts and the rectangular array of starts are inverse
on the m*n cells. The auxiliary values outside the rectangle are zero. -/
def tableStart (y : Fin (m * n) → ℝ) : ℕ → ℕ → ℝ :=
  extend (fun a : Fin m × Fin n => y (cell a.1 a.2))

def listStart (s : ℕ → ℕ → ℝ) (a : Fin (m * n)) : ℝ :=
  s a.divNat.val a.modNat.val

@[simp] theorem tableStart_cell (y : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    tableStart y i.val j.val = y (cell i j) := by
  simp only [tableStart, extend, dif_pos i.isLt, dif_pos j.isLt]

@[simp] theorem listStart_cell (s : ℕ → ℕ → ℝ) (i : Fin m) (j : Fin n) :
    listStart s (cell i j) = s i.val j.val := by
  simp only [listStart, divNat_cell, modNat_cell]

theorem feasible_iff_rectangular (y : Fin (m * n) → ℝ) (C : ℝ) :
    (input p hm hn).Feasible y C ↔ Rectangular p (tableStart y) m n C := by
  rw [input_feasible_iff_grid, rectangular_iff_feasible p _ C hm hn, tableStart, restrict_extend]

theorem rectangular_iff_input_feasible (s : ℕ → ℕ → ℝ) (C : ℝ) :
    Rectangular p s m n C ↔ (input p hm hn).Feasible (listStart s) C := by
  rw [input_feasible_iff_grid, rectangular_iff_feasible p _ C hm hn]
  simp only [listStart_cell]
  rfl

theorem exists_feasible_iff_rectangular (C : ℝ) :
    (∃ y, (input p hm hn).Feasible y C) ↔ ∃ s, Rectangular p s m n C := by
  constructor
  · rintro ⟨y, h⟩
    exact ⟨tableStart y, (feasible_iff_rectangular p hm hn y C).mp h⟩
  · rintro ⟨s, h⟩
    exact ⟨listStart s, (rectangular_iff_input_feasible p hm hn s C).mp h⟩

end PaperLink.Flow
