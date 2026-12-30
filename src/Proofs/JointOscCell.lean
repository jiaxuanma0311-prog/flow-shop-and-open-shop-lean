import JointOscBins
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Finset
open FlowShop.Entropy (phi)
noncomputable section

variable {T : ℕ} {S : ℝ} {x : ℕ → ℝ} {z : Clock T → ℝ}

private theorem step_log {v w a b : ℝ} (v0 : 0 ≤ v)
    (ha : v ≤ a ∧ a ≤ w) (hb : v ≤ b ∧ b ≤ w) :
    Real.log (1+v) ≤ phi (1+a) (1+b) ∧ phi (1+a) (1+b) ≤ Real.log (1+w) := by
  have p : 0 < 1+v := by linarith
  have pa : 0 < 1+a := by linarith
  have pb : 0 < 1+b := by linarith
  rcases le_total (1+a) (1+b) with le|le
  · obtain ⟨l,r⟩ := FlowShop.Entropy.phi_between pa pb le
    exact ⟨(Real.log_le_log p (by linarith)).trans l,r.trans (Real.log_le_log pb (by linarith))⟩
  rw [FlowShop.Entropy.phi_symm]
  obtain ⟨l,r⟩ := FlowShop.Entropy.phi_between pb pa le
  exact ⟨(Real.log_le_log p (by linarith)).trans l,r.trans (Real.log_le_log pa (by linarith))⟩

private theorem span_le (x : ℕ → ℝ) {l r u v : ℕ}
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) :
    x v - x u ≤ ∑ j ∈ Ico l r, |x (j+1) - x j| := by
  have f (i k : ℕ) (hi : i ∈ Icc l r) (hk : k ∈ Icc l r) (le : i ≤ k) :
      |x k - x i| ≤ ∑ j ∈ Ico l r, |x (j+1) - x j| := by
    rw [← sum_Ico_sub x le]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (mem_Icc.mp hi).1 (mem_Icc.mp hk).2) (fun _ _ _ => abs_nonneg _))
  refine (le_abs_self _).trans ?_
  rcases le_total u v with e|e
  · exact f _ _ hu hv e
  rw [abs_sub_comm]
  exact f _ _ hv hu e

/-- The weight at a slot is paid by the occupancy there. This cancels
    the large slope of log near a nearly empty block. -/
theorem cell_osc (sp : 0 < S) (nn : ∀ i, 0 ≤ z i)
    (hx : ∀ t ≤ T+1, 0 ≤ x t ∧ x t ≤ S)
    (occ : ∀ t ≤ T, S*z (atSlot T t) ≤ x t)
    {l r i : ℕ} (lr : l ≤ r) (rt : r ≤ T+1) (hi : i ∈ Ico l r) :
    |z (atSlot T i) * phi (1+x i) (1+x (i+1)) -
      z (atSlot T i) * phi (1+x l) (1+x r)| ≤
    1/S*(1+Real.log (1+S)) * ∑ j ∈ Ico l r, |x (j+1)-x j| := by
  have lb : l ∈ Icc l r := mem_Icc.mpr ⟨le_rfl,lr⟩
  have rb : r ∈ Icc l r := mem_Icc.mpr ⟨lr,le_rfl⟩
  obtain ⟨u,hu,mn⟩ := exists_min_image (Icc l r) x ⟨l,lb⟩
  obtain ⟨v,hv,mx⟩ := exists_max_image (Icc l r) x ⟨l,lb⟩
  have box (j) (hj : j ∈ Icc l r) := And.intro (mn j hj) (mx j hj)
  have un := (hx u ((mem_Icc.mp hu).2.trans rt)).1
  have vs := (hx v ((mem_Icc.mp hv).2.trans rt)).2
  obtain ⟨il,ir⟩ := mem_Ico.mp hi
  have ib := mem_Icc.mpr ⟨il,ir.le⟩
  have a := step_log un (box i ib) (box (i+1) (mem_Icc.mpr ⟨by omega,ir⟩))
  have b := step_log un (box l lb) (box r rb)
  have vw := mn _ hv
  have gp := Real.log_le_log (by linarith : 0 < 1+x u)
    (add_le_add_left vw 1 : 1+x u ≤ 1+x v)
  have lg := Real.log_nonneg (by linarith : 1 ≤ 1+S)
  rw [← mul_sub,abs_mul,abs_of_nonneg (nn _)]
  calc
    _ ≤ z (atSlot T i)*(Real.log (1+x v)-Real.log (1+x u)) :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (nn _)
    _ ≤ (x v / S)*(Real.log (1+x v)-Real.log (1+x u)) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ sp).mpr (by
        rw [mul_comm]
        exact (occ _ (by omega)).trans (mx i ib))) (sub_nonneg.mpr gp)
    _ = 1/S*(x v*(Real.log (1+x v)-Real.log (1+x u))) := by ring
    _ ≤ 1/S*((1+Real.log (1+S))*(x v-x u)) :=
      mul_le_mul_of_nonneg_left (block_oscillation un vw vs) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (span_le x hu hv) (by positivity)

end
end FlowShop.CurrentPaths.Joint.Survival
