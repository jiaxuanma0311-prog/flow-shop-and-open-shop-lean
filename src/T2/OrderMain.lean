import T2.OrderReal
import TailParamsMain
namespace FinalT2.Order
open SharpFlow FlowShop Finset

variable {m n i j k r U : ℕ} {p ρ : Grid}

open SharpFlow.Advice.Eliminate SharpFlow.Advice.Eliminate.Wiring.Threshold

/-- Bounding the value by the level, independently of the number of rounds,
also bounds every intermediate completion in the machine implementation. -/
theorem level_bound (bounded : ∀ i j, i < m → j < n → p i j ≤ U)
    (ρ : Grid) (r : ℕ) (i j : ℕ) (hi : i < m) (hj : j < n) :
    steps n p ρ r i j ≤ level n ρ i j * U := by
  induction r generalizing i j with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have prev (a b) (ha : a < m) (hb : b < n) (h : level n ρ a b < level n ρ i j) :
        steps n p ρ r a b + p a b ≤ level n ρ i j * U := by
      have l := Nat.mul_le_mul_right U (show level n ρ a b + 1 ≤ level n ρ i j from h)
      rw [Nat.succ_mul] at l
      exact (Nat.add_le_add (ih a b ha hb) (bounded a b ha hb)).trans l
    rw [steps,step]
    apply max_le
    · split
      · exact Nat.zero_le _
      exact prev _ _ (by omega) hj (previous (by omega) hj ρ)
    · apply Finset.sup_le
      intro l hl
      have h := mem_range.mp hl
      split
      · exact prev _ _ hi h (earlier h (by assumption))
      exact Nat.zero_le _

theorem completion_bound (bounded : ∀ i j, i < m → j < n → p i j ≤ U)
    (ρ : Grid) (r : ℕ) (i j : ℕ) (hi : i < m) (hj : j < n) :
    steps n p ρ r i j + p i j ≤ m*n*U := by
  have h := Nat.mul_le_mul_right U
    (show level n ρ i j+1 ≤ m*n from level_lt hi hj ρ)
  rw [Nat.succ_mul] at h
  exact (Nat.add_le_add (level_bound bounded ρ r i j hi hj) (bounded i j hi hj)).trans h

theorem restriction_bound (valid : Restricted p m n) (hm : n ≤ m) (ρ : Grid) :
    span m n p ρ ≤ m^2*((m^2+1)*m+1) := by
  have h : span m n p ρ ≤ m*n*((m^2+1)*m+1) :=
    span_le _ _ _ _ _ (completion_bound (fun i j hi hj => ((valid i hi).2 j hj).2) ρ (m*n))
  exact h.trans (Nat.mul_le_mul_right _ (by rw [pow_two];exact Nat.mul_le_mul_left m hm))

theorem finish (rows : StrictRows m n ρ) (hm : 0 < m) (hn : 0 < n) (p : Grid) :
    Finishes p (fun i j => (earliest m n p ρ i j : ℝ)) m n (span m n p ρ) := by
  obtain ⟨i,j,hi,hj,h⟩ := attained hm hn p ρ
  refine ⟨real_at_span rows p,i,j,hi,hj,?_⟩
  dsimp only
  exact_mod_cast h

theorem canonical (rows : StrictRows m n ρ) (valid : Restricted p m n)
    (hn : 2 ≤ n) (hm : n ≤ m) :
    let t := earliest m n p ρ
    let u := fun i j => (t i j : ℝ)
    Compose.Schedule p t m n (span m n p ρ) ∧
    Finishes p u m n (span m n p ρ) ∧ Respects m n p ρ u ∧
    span m n p ρ ≤ m^2*((m^2+1)*m+1) ∧
    ∀ s C, RealTimes.Rectangular p s m n C → Respects m n p ρ s →
      (∀ i j, i < m → j < n → u i j ≤ s i j) ∧ (span m n p ρ : ℝ) ≤ C := by
  exact ⟨schedule rows p,finish rows (by omega) (by omega) p,respects _ _ _ _,
    restriction_bound valid hm ρ,fun _ _ run ord =>
      ⟨dominates run ord,span_dominates (by omega) (by omega) run ord⟩⟩

#print axioms canonical
#print axioms remap
#print axioms completion_bound

end FinalT2.Order

