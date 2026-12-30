import T2.OrderStable
import Mathlib.Data.Finset.Max
namespace FinalT2.Order
open SharpFlow FlowShop Finset

variable {m n i j k r U : ℕ} {p ρ : Grid}

variable {s : ℕ → ℕ → ℝ} {C : ℝ}

theorem steps_floor (run : RealTimes.Rectangular p s m n C)
    (ord : Respects m n p ρ s) (r : ℕ) (i j : ℕ) (hi : i < m) (hj : j < n) :
    steps n p ρ r i j ≤ ⌊s i j⌋₊ := by
  induction r generalizing i j with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [steps,step]
    apply max_le
    · split
      · exact Nat.zero_le _
      have lt : i-1 < i := by omega
      exact (Nat.add_le_add_right (ih (i-1) j (lt.trans hi) hj) _).trans
        (RealTimes.floor_step (run.nonneg _ _ (lt.trans hi) hj) (run.route _ _ _ lt hi hj))
    · apply Finset.sup_le
      intro k hk
      have kn := mem_range.mp hk
      split
      · rename_i rk
        exact (Nat.add_le_add_right (ih i k hi kn) _).trans
          (RealTimes.floor_step (run.nonneg i k hi kn) (ord i k j hi kn hj rk))
      exact Nat.zero_le _

theorem dominates (run : RealTimes.Rectangular p s m n C)
    (ord : Respects m n p ρ s) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (earliest m n p ρ i j : ℝ) ≤ s i j :=
  (Nat.cast_le.mpr (steps_floor run ord (m*n) i j hi hj)).trans
    (Nat.floor_le (run.nonneg _ _ hi hj))

theorem respects (m n : ℕ) (p ρ : Grid) :
    Respects m n p ρ (fun i j => (earliest m n p ρ i j : ℝ)) := by
  intro i j k hi hj hk e
  dsimp only
  exact_mod_cast machine p hi hj hk e

def span (m n : ℕ) (p ρ : Grid) : ℕ :=
  (range m).sup fun i => (range n).sup fun j => earliest m n p ρ i j + p i j

theorem span_le (m n : ℕ) (p ρ : Grid) (t : ℕ)
    (bound : ∀ i j, i < m → j < n → earliest m n p ρ i j + p i j ≤ t) :
    span m n p ρ ≤ t := by
  refine Finset.sup_le (fun i hi => Finset.sup_le (fun j hj => ?_))
  exact bound i j (mem_range.mp hi) (mem_range.mp hj)

theorem cap (p ρ : Grid) (hi : i < m) (hj : j < n) :
    earliest m n p ρ i j + p i j ≤ span m n p ρ := by
  let f := fun i j => earliest m n p ρ i j + p i j
  exact (Finset.le_sup (f:=f i) (mem_range.mpr hj)).trans
    (Finset.le_sup (f:=fun i => (range n).sup (f i)) (mem_range.mpr hi))

theorem attained (hm : 0 < m) (hn : 0 < n) (p ρ : Grid) :
    ∃ i j, i < m ∧ j < n ∧ earliest m n p ρ i j + p i j = span m n p ρ := by
  let f := fun i j => earliest m n p ρ i j + p i j
  obtain ⟨i,hi,u⟩ := exists_max_image (range m) (fun i => (range n).sup (f i))
    ⟨0,mem_range.mpr hm⟩
  obtain ⟨j,hj,v⟩ := exists_max_image (range n) (f i) ⟨0,mem_range.mpr hn⟩
  exact ⟨i,j,mem_range.mp hi,mem_range.mp hj,le_antisymm
    (cap p ρ (mem_range.mp hi) (mem_range.mp hj))
    ((Finset.sup_le u).trans (Finset.sup_le v))⟩

theorem span_bound (bounded : ∀ i j, i < m → j < n → p i j ≤ U) (ρ : Grid) :
    span m n p ρ ≤ (m*n+1)*U := by
  rw [Nat.succ_mul]
  exact span_le _ _ _ _ _ fun i j hi hj =>
    Nat.add_le_add (earliest_bound bounded ρ i j hi hj) (bounded i j hi hj)

theorem span_dominates (hm : 0 < m) (hn : 0 < n)
    (run : RealTimes.Rectangular p s m n C) (ord : Respects m n p ρ s) :
    (span m n p ρ : ℝ) ≤ C := by
  obtain ⟨i,j,hi,hj,eq⟩ := attained hm hn p ρ
  rw [←eq,Nat.cast_add]
  exact (add_le_add_right (dominates run ord i j hi hj) _).trans (run.cap i j hi hj)

theorem schedule (rows : StrictRows m n ρ) (p : Grid) :
    Compose.Schedule p (earliest m n p ρ) m n (span m n p ρ) := by
  refine ⟨fun i j hi hj => cap p ρ hi hj,fun _ _ _ lt hk hj => route p ρ lt hk hj,?_⟩
  intro i j k hi jk hk _ _
  have hj := jk.trans hk
  rcases lt_trichotomy (ρ i j) (ρ i k) with lt|eq|gt
  · exact Or.inl (machine p hi hj hk lt)
  · exact (jk.ne (rows i j k hi hj hk eq)).elim
  · exact Or.inr (machine p hi hk hj gt)

theorem real_at_span (rows : StrictRows m n ρ) (p : Grid) :
    RealTimes.Rectangular p (fun i j => (earliest m n p ρ i j : ℝ)) m n (span m n p ρ) := by
  have run := schedule rows p
  refine ⟨fun _ _ _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j hi hj
    exact_mod_cast run.cap i j hi hj
  · intro i k j lt hk hj
    exact_mod_cast run.route i k j lt hk hj
  · intro i j k hi jk hk hp hq
    exact_mod_cast run.mutex i j k hi jk hk hp hq

theorem real_schedule (rows : StrictRows m n ρ)
    (bounded : ∀ i j, i < m → j < n → p i j ≤ U) :
    RealTimes.Rectangular p (fun i j => (earliest m n p ρ i j : ℝ)) m n (((m*n+1)*U : ℕ):ℝ) := by
  have run := real_at_span rows p
  exact ⟨run.nonneg,fun i j hi hj => (run.cap i j hi hj).trans
    (Nat.cast_le.mpr (span_bound bounded ρ)),run.route,run.mutex⟩

#print axioms schedule
#print axioms real_schedule
#print axioms dominates
#print axioms span_dominates

end FinalT2.Order

