import JointOscCell
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

variable {T : ℕ} {S A : ℝ} {x : ℕ → ℝ} {z : Clock T → ℝ}

theorem osc_zero (z : Clock T → ℝ) (x : ℕ → ℝ) :
    |Q z x - Q (binsZ z 0) (fun t => x (boundary T 0 t))| = 0 := by
  rw [abs_eq_zero,sub_eq_zero]
  have exact_cut (t : ℕ) : cut 0 t = t := by
    cases t <;> simp [cut,add_comm]
  have bd (t) (ht : t ≤ T+1) : boundary T 0 t = t := by
    rw [boundary,exact_cut,min_eq_right ht]
  apply sum_congr rfl
  intro t ht
  have e : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
  rw [binsZ_interval z 0 _ e,bd t (by omega),bd (t+1) (by omega)]
  simp [bd t (by omega),bd (t+1) (by omega)]

theorem osc (h : ℕ) (sp : 0 < S) (nn : ∀ i, 0 ≤ z i)
    (hx : ∀ t ≤ T+1, 0 ≤ x t ∧ x t ≤ S)
    (occ : ∀ t ≤ T, S*z (atSlot T t) ≤ x t)
    (tv : ∑ t ∈ range (T+1), |x (t+1)-x t| ≤ A) :
    |Q z x - Q (binsZ z h) (fun t => x (boundary T h t))| ≤
      (2:ℝ)^h/S*(1+Real.log (1+S))*A := by
  let F := fun t => z (atSlot T t) * phi (1+x t) (1+x (t+1))
  let V := fun t => |x (t+1)-x t|
  let R := fun t => Ico (boundary T h t) (boundary T h (t+1))
  let D := (2:ℝ)^h/S*(1+Real.log (1+S))
  have lg := Real.log_nonneg (by linarith : 1 ≤ 1+S)
  have per (t : ℕ) (ht : t ∈ range (T+1)) :
      |(∑ i ∈ R t, F i) - binsZ z h (atSlot T t) *
        phi (1+x (boundary T h t)) (1+x (boundary T h (t+1)))| ≤
        D * ∑ i ∈ R t, V i := by
    let a := 1/S*(1+Real.log (1+S)) * ∑ i ∈ R t, V i
    have hv : 0 ≤ ∑ i ∈ R t, V i := sum_nonneg (fun i _ => abs_nonneg _)
    have ha : 0 ≤ a := by unfold a; positivity
    have width : ((R t).card : ℝ) ≤ 2^h := by
      unfold R
      rw [Nat.card_Ico]
      exact_mod_cast width_le T h t
    rw [binsZ_interval z h t (Nat.le_of_lt_succ (mem_range.mp ht)),sum_mul]
    unfold R
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ a (fun i hi =>
      cell_osc sp nn hx occ (boundary_mono T h t) (min_le_left _ _) hi)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right width ha).trans_eq ?_
    unfold D a R
    ring
  change |(∑ i ∈ range (T+1), F i) - _| ≤ D*A
  rw [← sum_blocks T h F, Q, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum per).trans ?_)
  rw [← mul_sum]
  unfold R
  rw [sum_blocks]
  exact mul_le_mul_of_nonneg_left tv (by unfold D; positivity)

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.osc
#print axioms FlowShop.CurrentPaths.Joint.Survival.osc_zero
