import Closing
import Chi

/-! Summation through the sequence of resolutions. This module starts
with explicit recurrence, overlap, coarse and potential estimates, not
with a relative entropy bound. -/
namespace FlowShop.CurrentPaths
open Real Finset Reveal
noncomputable section

theorem sum_resolutions (Y : ℕ → ℝ) {β W : ℝ} {n : ℕ}
    (bp : 0 < β) (bu : β ≤ 1) (wn : 0 ≤ W)
    (step : ∀ i < n, Y i ≤ W+(1-β/4)*Y (i+1))
    (tail : (1-β/4)^n * Y n ≤ 1) :
    β * Y 0 ≤ 4*W+β := by
  have pp : 0 ≤ 1-β/4 := by linarith
  have ind : ∀ i ≤ n, β*Y 0 - 4*W ≤ (1-β/4)^i*(β*Y i - 4*W) := by
    intro i h
    induction i with
    | zero => simp
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg pp i)
      linarith [mul_le_mul_of_nonneg_left (step i h) bp.le]
  linarith [ind n le_rfl,mul_le_mul_of_nonneg_left tail bp.le,mul_nonneg (pow_nonneg pp n) wn]

theorem estimate_cost (Y : ℕ → ℝ) {n : ℕ} {β θ A C D E K g : ℝ}
    (bp : 0 < β) (bu : β ≤ 1) (tp : 0 < θ) (sq : θ^2 = β)
    (cn : 0 ≤ C) (en : 0 ≤ E)
    (step : ∀ i < n, Y i ≤ (E+3*C)+(1-β/4)*Y (i+1))
    (tail : (1-β/4)^n * Y n ≤ 1)
    (replace : C ≤ 8*(g+K)+E)
    (potential : D ≤ A + θ*C + 8*(β^2/θ)*Y 0) :
    D ≤ A + θ*(776*K+129*E+8*β) + 776*θ*g := by
  have h := sum_resolutions Y bp bu (by positivity) step tail
  rw [show β^2/θ = β*θ by
    rw [div_eq_iff tp.ne']
    linear_combination -β*sq] at potential
  linarith [mul_le_mul_of_nonneg_left h tp.le,mul_le_mul_of_nonneg_left replace tp.le]

variable {I K X : Type} [Fintype I] [Fintype K] [Fintype X]

/-- Replacing the two exit laws by Z at fine resolution. The factor
8 here comes from χ ≤ 4 fork and J = (sum fork)/2. -/
theorem exit_replacement (x y z w : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, χ (x i) (y i) ≤ 8*((∑ i, fork (z i) (w i))/2) +
      3*∑ i, (|x i-z i|+|y i-w i|) := by
  have point (i) : χ (x i) (y i) ≤ 4*fork (z i) (w i) + 3*(|x i-z i|+|y i-w i|) :=
    (χ_lipschitz (hx i) (hy i) (hz i) (hw i)).trans
      (add_le_add (fork_low (hz i) (hw i)) le_rfl)
  have h := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  linarith

theorem divergence_from_scales (p : K → X → ℝ) (q q₀ : X → ℝ) (f c : K → Reveal X)
    (hp : ∀ k x, 0 ≤ p k x) (hq : ∀ x, 0 ≤ q x) (hq₀ : ∀ x, 0 < q₀ x)
    (ac : ∀ k x, 0 < p k x → 0 < q x)
    (p1 : ∀ k, ∑ x, p k x = 1) (q1 : ∑ x, q x = 1) (one : ∑ x, q₀ x = 1)
    {z A H E β θ : ℝ} (zp : 0 < z) (ratio : ∀ x, q x ≤ 13*z^2*q₀ x)
    (ff : ∀ k, full (f k)) (fc : ∀ k, full (c k)) (rf : ∀ k, Refines (f k) (c k))
    (ok : ∀ k, fair q₀ (f k)) (bp : 0 < β) (bu : β ≤ 1) (tp : 0 < θ) (sq : θ^2 = β)
    (small : 3*(776*θ) ≤ 1/2) (en : 0 ≤ E) (C : K → ℝ) (Y : K → ℕ → ℝ)
    {n : ℕ} (cn : ∀ k, 0 ≤ C k)
    (step : ∀ k i, i < n → Y k i ≤ (E+3*C k)+(1-β/4)*Y k (i+1))
    (tail : ∀ k, (1-β/4)^n * Y k n ≤ 1)
    (replace : ∀ k, C k ≤ 8*charge (p k) (f k)+E)
    (coarse : ∀ k, charge (p k) (c k) ≤ H)
    (potential : ∀ k, kl (p k) q ≤ A + θ*C k + 8*(β^2/θ)*Y k 0)
    (overlap : z * (∑ k, G (f k) (c k) q) ≤ (Fintype.card K : ℝ)) :
    ∑ k, kl (p k) q ≤ (Fintype.card K : ℝ) *
      (2 * ((A+θ*(776*H+129*E+8*β))+776*θ*(log 13+8))) := by
  refine divergence_bound p q q₀ f c hp hq hq₀ ac p1 q1 one zp ratio ff fc rf ok
    (by positivity) small ?_ overlap
  intro k
  apply estimate_cost (Y k) bp bu tp sq (cn k) en (step k) (tail k) _ (potential k)
  unfold G
  linarith [replace k,coarse k]

end
end FlowShop.CurrentPaths