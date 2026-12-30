import T2.SlotsPath
import T2.SlotsCoarse
import T2.SlotsChi
import T2.SlotsEdges

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Reference Joint.Family Joint.Kernel SharpFlow.Window

/-- The two geometric sums on either side of the recurrence for B_j. -/
theorem iterate (v : ℕ → ℝ) (r : ℕ) {w a m : ℝ}
    (step : ∀ i, i < r → v i ≤ (1-sigma/16)*v (i+1)+2*w+a)
    (end_term : (1-sigma/16)^r * v r ≤ m) (nn : 0 ≤ 2*w+a) :
    v 0 ≤ 32*w/sigma + 16*a/sigma + m := by
  let u := (2*w+a)*16/sigma
  let c := 1-sigma/16
  have pos : 0 < sigma := by norm_num [sigma]
  have cp : 0 ≤ c := by norm_num [c,sigma]
  have up : 0 ≤ u := by unfold u; positivity
  have cancel : c*u+2*w+a=u := by unfold c u;field_simp;ring
  have loop (i : ℕ) (le : i ≤ r) : v 0-u ≤ c^i*(v i-u) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      apply (ih (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg cp _)
      change v i-u ≤ c*(v (i+1)-u)
      have e : v i ≤ c*v (i+1)+2*w+a := step i le
      linarith only [cancel,e]
  have h := loop r le_rfl
  have cost : u=32*w/sigma+16*a/sigma := by unfold u;ring
  change c^r*v r ≤ m at end_term
  linarith only [h,cost,end_term,mul_nonneg (pow_nonneg cp r) up]

theorem from_potential {v : ℕ → ℝ} {r : ℕ} {a w m k d z : ℝ} (pos : 1/50 ≤ z)
    (step : ∀ i, i < r → v i ≤ (1-sigma/16)*v (i+1)+2*w+a)
    (tail : (1-sigma/16)^r*v r ≤ m) (nn : 0 ≤ w) (ap : 0 ≤ a) (mp : 0 ≤ m)
    (bound : d ≤ k + (2*bSmall*w + (4*sigma^2/bSmall)*v 0)/z) :
    d ≤ k + 50*(4*sigma^2/bSmall)*(16*a/sigma+m) + 4*(1/256)*(w/z) := by
  have low : 0 < z := by linarith
  have h := iterate v r step tail (by linarith)
  have e : 0 ≤ 50*(4*sigma^2/bSmall)*(16*a/sigma+m) := by
    unfold sigma bSmall
    positivity
  have b := mul_le_mul_of_nonneg_left pos e
  apply bound.trans
  rw [add_assoc,add_le_add_iff_left,div_le_iff₀ low,add_mul,mul_assoc _ (w/z) z,div_mul_cancel₀ _ low.ne']
  norm_num [bSmall,sigma,div_eq_mul_inv] at h b ⊢
  linarith only [h,b,nn]

/-- A fine estimate and the grouped entry/exit and exit/read estimates
at this k suffice. No entropy bound on any key is assumed. -/
theorem from_grouping (hp : 2 ≤ P) (hs : 4 ≤ s) (even : 2 ∣ s)
    (B : Finset (ℕ × ℕ)) (rangeJ : ∀ z ∈ B, z.1 < 2^depth P) (k : Key P)
    (z : 1/50 ≤ massAt P s B (parameters P hp) k)
    (E R : Profile (horizon s P)) (e : NN E) (r : NN R)
    {a c : ℝ}
    (early_bound : forest (early P (readProfile (prob P s B (parameters P hp) k)
      (massAt P s B (parameters P hp) k)) E R) (initialJ s) (depth P) k.val [] ≤ a)
    (late_bound : forest (late P E R) (initialJ s) (depth P) k.val [] ≤ c) :
    CoarseEstimate hp s B k (1600*(a+c)) := by
  have zp : 0 < massAt P s B (parameters P hp) k := by linarith
  have law := lawF_support (experiment_valid P s B (parameters P hp) k) rangeJ
    (show s*P < horizon s P from (horizon_bounds hs hp).1) hs even zp
  exact coarse_bounded P law.1 z e r (initialJ s) k.val early_bound late_bound

#print axioms from_potential
#print axioms from_grouping
#print axioms export_bound

end
end FinalT2.Path.Slots

