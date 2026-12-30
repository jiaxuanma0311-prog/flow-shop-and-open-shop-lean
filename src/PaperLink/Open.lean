import T4.Base
import ShopModel.Floor

namespace PaperLink.OpenShop

variable {M J : Type}

/-- Every machine-job pair represents an operation, including zero entries. -/
def processing (P : M → J → ℕ) (x : M × J) : ℕ := P x.1 x.2

def before (_ _ : M × J) : Prop := False

def conflict (x y : M × J) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ x.1 ≠ y.1)

abbrev Achievable (P : M → J → ℕ) (C : ℝ) : Prop :=
  ShopModel.Achievable (processing P) before conflict C

variable {P : M → J → ℕ} {C : ℝ} {T : ℕ}

private theorem cast_gap {a p b : ℕ} : (a : ℝ) + p ≤ (b : ℝ) ↔ a + p ≤ b := by
  rw [← Nat.cast_add, Nat.cast_le]

private theorem cast_apart {a p b q : ℕ} :
    ((a : ℝ) + p ≤ (b : ℝ) ∨ (b : ℝ) + q ≤ (a : ℝ)) ↔ FinalT4.Apart a p b q :=
  or_congr cast_gap cast_gap

/-- Preserve the positive operations of an integral schedule and place all
zero operations at time zero. The latter have no deadline in FinalT4.Schedule. -/
theorem schedule_to_real {s : M → J → ℕ} (hs : FinalT4.Schedule P T s)
    (ht : (T : ℝ) ≤ C) :
    ShopModel.Feasible (processing P) before conflict
      (fun x => if 0 < P x.1 x.2 then (s x.1 x.2 : ℝ) else 0) C := by
  have hc := (Nat.cast_nonneg T).trans ht
  refine ⟨hc, ?_, ?_, ?_⟩
  · rintro ⟨m, j⟩
    by_cases hp : 0 < P m j
    · simp only [processing, if_pos hp]
      exact ⟨Nat.cast_nonneg _, (cast_gap.mpr (hs.fin m j hp)).trans ht⟩
    · simp [processing, Nat.eq_zero_of_not_pos hp, hc]
  · intro _ _ h
    exact False.elim h
  · rintro ⟨m, j⟩ ⟨n, k⟩ h hp hq
    change 0 < P m j at hp
    change 0 < P n k at hq
    simp only [processing, if_pos hp, if_pos hq]
    apply cast_apart.mpr
    change (m = n ∧ j ≠ k) ∨ (j = k ∧ m ≠ n) at h
    rcases h with ⟨rfl, hjk⟩ | ⟨rfl, hmn⟩
    · exact hs.row m j k hjk hp hq
    · exact hs.col j m n hmn hp hq

/-- The common flooring theorem preserves both kinds of conflict. -/
theorem real_to_schedule {s : M × J → ℝ}
    (hs : ShopModel.Feasible (processing P) before conflict s C) :
    FinalT4.Schedule P ⌊C⌋₊ (fun m j => ⌊s (m, j)⌋₊) where
  fin m j _ := cast_gap.mp (hs.floor.times (m, j)).2
  row m j k hjk hp hq :=
    cast_apart.mp (hs.floor.separated (m, j) (m, k) (.inl ⟨rfl, hjk⟩) hp hq)
  col j m n hmn hp hq :=
    cast_apart.mp (hs.floor.separated (m, j) (n, j) (.inr ⟨rfl, hmn⟩) hp hq)

/-- Nonnegativity matters for negative deadlines, even with no operations. -/
theorem achievable_iff (P : M → J → ℕ) (C : ℝ) :
    Achievable P C ↔ 0 ≤ C ∧ FinalT4.Feasible P ⌊C⌋₊ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨hs.nonneg, _, real_to_schedule hs⟩
  · rintro ⟨hc, s, hs⟩
    exact ⟨_, schedule_to_real hs (Nat.floor_le hc)⟩

theorem achievable_iff_floor (P : M → J → ℕ) (hc : 0 ≤ C) :
    Achievable P C ↔ FinalT4.Feasible P ⌊C⌋₊ :=
  (achievable_iff P C).trans (and_iff_right hc)

theorem achievable_iff_nat (P : M → J → ℕ) (T : ℕ) :
    Achievable P (T : ℝ) ↔ FinalT4.Feasible P T := by
  rw [achievable_iff_floor P (Nat.cast_nonneg T), Nat.floor_natCast]

/-- An attainable integer deadline with no feasible predecessor is optimal
even among real schedules. At zero the second hypothesis is vacuous. -/
theorem real_optimum (ht : FinalT4.Feasible P T)
    (hprev : 0 < T → ¬ FinalT4.Feasible P (T - 1)) :
    IsLeast {C : ℝ | Achievable P C} (T : ℝ) := by
  refine ⟨(achievable_iff_nat P T).mpr ht, ?_⟩
  intro C hc
  obtain ⟨hn, s, hs⟩ := (achievable_iff P C).mp hc
  suffices T ≤ ⌊C⌋₊ from (Nat.cast_le.mpr this).trans (Nat.floor_le hn)
  by_contra h
  have hm : ⌊C⌋₊ ≤ T - 1 := by omega
  exact hprev (by omega) ⟨s, fun m j hp => (hs.fin m j hp).trans hm, hs.row, hs.col⟩

theorem real_optimum_of_gap (ht : FinalT4.Feasible P T)
    (hprev : ¬ FinalT4.Feasible P (T - 1)) :
    IsLeast {C : ℝ | Achievable P C} (T : ℝ) :=
  real_optimum ht (fun _ => hprev)

end PaperLink.OpenShop
