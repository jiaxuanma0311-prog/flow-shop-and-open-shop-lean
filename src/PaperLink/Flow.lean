import ShopModel.Job
import RealTimes

/-! The real-time rectangular flow-shop model of Theorem 2 and the
common model have identical feasible schedules on the input rectangle. -/

namespace PaperLink.Flow

open ShopModel FlowShop.Balance FlowShop.RealTimes

/-- A job visits every machine exactly once, in increasing index order.
The first coordinate of a matrix entry is its machine. -/
def routed (p : Matrix) (m n : ℕ) : Routed n m (Fin m × Fin n) where
  owner := Prod.snd
  machine := Prod.fst
  pos a := a.1.val
  time a := p a.1.val a.2.val
  unique _ _ hj hi := Prod.ext (Fin.ext hi) hj

variable {m n : ℕ}

/-- Values outside the input rectangle are immaterial. -/
def restrict (s : ℕ → ℕ → ℝ) : Fin m × Fin n → ℝ :=
  fun a => s a.1.val a.2.val

def extend (t : Fin m × Fin n → ℝ) (i j : ℕ) : ℝ :=
  if hi : i < m then
    if hj : j < n then t (⟨i, hi⟩, ⟨j, hj⟩) else 0
  else 0

theorem restrict_extend (t : Fin m × Fin n → ℝ) : restrict (extend t) = t := by
  funext a
  simp only [restrict, extend, dif_pos a.1.isLt, dif_pos a.2.isLt]

/-- A deadline in the rectangular model is nonnegative because the
input rectangle is nonempty. On each job the route already gives
separation, including all precedence constraints involving zero times. -/
theorem rectangular_iff_feasible (p : Matrix) (s : ℕ → ℕ → ℝ) (C : ℝ)
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Rectangular p s m n C ↔
      Feasible (routed p m n).time (routed p m n).before (routed p m n).conflict
        (restrict s) C := by
  constructor
  · intro h
    have hm' : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (add_nonneg (h.nonneg 0 0 hm' hn) (Nat.cast_nonneg (p 0 0))).trans
        (h.cap 0 0 hm' hn)
    · rintro ⟨i, j⟩
      exact ⟨h.nonneg _ _ i.isLt j.isLt, h.cap _ _ i.isLt j.isLt⟩
    · rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hjl, hik⟩
      change j = l at hjl
      subst l
      exact h.route _ _ _ hik k.isLt j.isLt
    · rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hne, he⟩ hp hq
      change i = k ∨ j = l at he
      rcases he with hik | hjl
      · subst k
        rcases lt_trichotomy j.val l.val with hlt | heq | hgt
        · exact h.mutex _ _ _ i.isLt hlt l.isLt hp hq
        · exact (hne (Prod.ext rfl (Fin.ext heq))).elim
        · exact (h.mutex _ _ _ i.isLt hgt j.isLt hq hp).symm
      · subst l
        rcases lt_trichotomy i.val k.val with hlt | heq | hgt
        · exact Or.inl (h.route _ _ _ hlt k.isLt j.isLt)
        · exact (hne (Prod.ext (Fin.ext heq) rfl)).elim
        · exact Or.inr (h.route _ _ _ hgt i.isLt j.isLt)
  · intro h
    refine ⟨fun i j hi hj => (h.times (⟨i, hi⟩, ⟨j, hj⟩)).1,
      fun i j hi hj => (h.times (⟨i, hi⟩, ⟨j, hj⟩)).2, ?_, ?_⟩
    · intro i k j hik hk hj
      exact h.route (⟨i, lt_trans hik hk⟩, ⟨j, hj⟩) (⟨k, hk⟩, ⟨j, hj⟩) ⟨rfl, hik⟩
    · intro i j k hi hjk hk hp hq
      refine h.separated (⟨i, hi⟩, ⟨j, lt_trans hjk hk⟩) (⟨i, hi⟩, ⟨k, hk⟩)
        ⟨?_, Or.inl rfl⟩ hp hq
      exact fun heq => hjk.ne (congrArg (fun a : Fin m × Fin n => a.2.val) heq)

/-- In particular the two models give the same feasible deadlines. -/
theorem exists_rectangular_iff_achievable (p : Matrix) (C : ℝ)
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∃ s, Rectangular p s m n C) ↔
      Achievable (routed p m n).time (routed p m n).before (routed p m n).conflict C := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨restrict s, (rectangular_iff_feasible p s C hm hn).mp h⟩
  · rintro ⟨t, h⟩
    refine ⟨extend t, (rectangular_iff_feasible p (extend t) C hm hn).mpr ?_⟩
    rw [restrict_extend]
    exact h

end PaperLink.Flow
