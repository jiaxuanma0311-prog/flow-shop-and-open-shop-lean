import ShopModel.Basic
import Mathlib.Order.Interval.Set.LinearOrder
namespace ShopModel

/-- Zero-length visits occupy the empty interval, even inside a positive visit. -/
theorem half_open {a b : ℝ} {p q : ℕ} :
    Disjoint (Set.Ico a (a + p)) (Set.Ico b (b + q)) ↔
      (0 < p → 0 < q → a + p ≤ b ∨ b + q ≤ a) := by
  rw [Set.disjoint_left]
  constructor
  · intro h hp hq
    by_contra! overlap
    have ha : a < a + (p : ℝ) := lt_add_of_pos_right _ (Nat.cast_pos.mpr hp)
    have hb : b < b + (q : ℝ) := lt_add_of_pos_right _ (Nat.cast_pos.mpr hq)
    exact h (a := max a b) ⟨le_max_left _ _, max_lt ha overlap.1⟩
      ⟨le_max_right _ _, max_lt overlap.2 hb⟩
  · intro h t ht hu
    have hap := lt_of_le_of_lt ht.1 ht.2
    have hbq := lt_of_le_of_lt hu.1 hu.2
    have hp : 0 < p := Nat.cast_pos.mp (pos_of_lt_add_right hap)
    have hq : 0 < q := Nat.cast_pos.mp (pos_of_lt_add_right hbq)
    exact (h hp hq).elim (fun k => not_le.mpr ht.2 (k.trans hu.1))
      (fun k => not_le.mpr hu.2 (k.trans ht.1))

theorem separated_iff {ι : Type*} (p : ι → ℕ) (start : ι → ℝ)
    (conflict : ι → ι → Prop) :
    (∀ i j, conflict i j →
      Disjoint (Set.Ico (start i) (start i + p i)) (Set.Ico (start j) (start j + p j))) ↔
    (∀ i j, conflict i j → 0 < p i → 0 < p j →
        start i + (p i : ℝ) ≤ start j ∨ start j + (p j : ℝ) ≤ start i) := by
  simp only [half_open]
end ShopModel
