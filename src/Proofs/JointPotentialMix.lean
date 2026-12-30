import JointFeeMatch
import JointStartCostRec
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

def toll (q : ℝ) (r d : ℕ) (w : Word) :=
  extra a.cfg.η q (price a r) (Real.log (1+a.S)) d (missing a d w)
def oneT (q : ℝ) (r d : ℕ) (w : Word) :=
  2*price a r + Real.log (1+a.S)*allowance a d w q

theorem acc (q : ℝ) (r d : ℕ) (w : Word) :
    oneT a q r (d+1) w + (toll a q r d (w++[false])+toll a q r d (w++[true]))/2 ≤
    toll a q r (d+1) w := by
  unfold toll oneT allowance extra
  rw [split_missing]
  push_cast
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
    (mul_nonneg a.cfg.nn (Real.log_nonneg (le_add_of_nonneg_right a.sp.le)))
  linarith only [pos]

theorem propagate {q F G H : ℝ} {r : ℕ}
    (lft : avg a d (w++[false]) ≤ pot a d (w++[false]) + F + toll a q r d (w++[false]))
    (rgt : avg a d (w++[true]) ≤ pot a d (w++[true]) + G + toll a q r d (w++[true]))
    (here : (pot a d (w++[false])+pot a d (w++[true]))/2 ≤
      pot a (d+1) w + H + oneT a q r (d+1) w) :
    avg a (d+1) w ≤ pot a (d+1) w + (H+(F+G)/2) + toll a q r (d+1) w := by
  rw [avg_step]
  linarith only [lft,rgt,here,acc a q r d w]

variable {a} {r : ℕ} {q : ℝ}

theorem leaf_gain (strict : Strict a) (hq : 0 < q) (r : ℕ) (hw : GoodWeight W)
    (fit : Inside a (d+1) 0 w m e W)
    (left : Inside a d 0 (w++[false]) m e W)
    (rgt : Inside a d 0 (w++[true]) m e W) :
    (pot a d (w++[false])+pot a d (w++[true]))/2 ≤
      pot a (d+1) w + 0 + oneT a q r (d+1) w := by
  have eq : (1:ℝ) = 1/a.S * (a.S/Forest.cap a.cfg 0) := by
    simp [cap,one_div,a.sp.ne']
  have imp : (0:ℕ) ≠ 0 → (2:ℝ)^0/Forest.cap a.cfg 0 ≤ 2/(2:ℝ)^r := by simp
  have b := combine strict hq (show (0:ℝ) ≤ 1/a.S from one_div_nonneg.mpr a.sp.le)
    hw hw hw fit left rgt eq eq zero_le_one le_rfl zero_le_one le_rfl imp imp imp
  rw [fee_same] at b
  exact b

end
end FlowShop.CurrentPaths.Joint.Survival
