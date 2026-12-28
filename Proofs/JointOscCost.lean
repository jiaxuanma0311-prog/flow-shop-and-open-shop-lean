import JointProfileEquation
import JointStartCost
import JointOscBound
import JointProfilesBounds
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

def GP (d : ℕ) (w : Word) (h : ℕ) :=
  Q (binsZ (Z a d w) h) (fun t => X a d w (boundary T h t))
def price (r : ℕ) := 8*(1+Real.log (1+a.S))/(2:ℝ)^r
def Strict := ∀ x t, (a.step x t).val < T+1 → t < a.step x t
theorem split_X (d : ℕ) (w : Word) (t : ℕ) :
    X a (d+1) w t = (X a d (w++[false]) t + X a d (w++[true]) t)/2 := by
  unfold X
  split
  · ring
  rw [split_part]
  ring
theorem split_Z (d : ℕ) (w : Word) (h : ℕ) (i : Clock T) :
    binsZ (Z a (d+1) w) h i =
      (binsZ (Z a d (w++[false])) h i + binsZ (Z a d (w++[true])) h i)/2 := by
  unfold binsZ Z
  simp only [split_part,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib]
theorem split_missing (d : ℕ) (w : Word) :
    missing a (d+1) w = (missing a d (w++[false])+missing a d (w++[true]))/2 := by
  unfold missing
  rw [split_part]
  ring

theorem price_nn (r : ℕ) : 0 ≤ price a r := by
  have h := Real.log_nonneg (le_add_of_nonneg_right a.sp.le)
  unfold price
  positivity
variable {a} {r h : ℕ}
theorem Inside.cost (fit : Inside a d j w m e W) (hw : GoodWeight W)
    (strict : Strict a) (sz : h ≠ 0 → (2:ℝ)^h / Forest.cap a.cfg j ≤ 2/(2:ℝ)^r) :
    |pot a d w - GP a d w h| ≤ price a r := by
  by_cases zero : h = 0
  · subst h
    exact (osc_zero _ _).le.trans (price_nn _ _)
  have lp := Real.log_nonneg (le_add_of_nonneg_right a.sp.le)
  have sp := a.sp
  have x := osc h sp (fit.Z_nn hw) (fit.X_range hw) (fit.Z_le_X hw strict) (fit.X_variation hw)
  apply x.trans
  calc
    _ = 2*((2:ℝ)^h/Forest.cap a.cfg j)*(1+Real.log (1+a.S)) := by
      have cp := positive a.cfg j
      field_simp [sp.ne',cp.ne']
      ring
    _ ≤ 2*(2/(2:ℝ)^r)*(1+Real.log (1+a.S)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sz zero) (by norm_num)) (by positivity)
    _ ≤ price a r := by
      unfold price
      field_simp
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end FlowShop.CurrentPaths.Joint.Survival
