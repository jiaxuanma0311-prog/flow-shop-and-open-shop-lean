import JointOscCost
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {r h n j' m' m'' : ℕ} {l b b' q : ℝ} {e' e'' : Law (Clock T)} {U V : Weight T}
def fee (h : ℕ) (e e' : Law (Clock T)) (p p' : Clock T → Law (Trace Word T)) (b b' : ℝ) :=
  (∑ i, fork (blend e p b (group h) i) (blend e' p' b' (group h) i))/2

theorem combine (strict : Strict a) (hq : 0 < q) (hl : 0 ≤ l)
    (hw : GoodWeight W) (hu : GoodWeight U) (hv : GoodWeight V)
    (parent : Inside a (d+1) n w m e W)
    (left : Inside a d j (w++[false]) m' e' U)
    (rgt : Inside a d j' (w++[true]) m'' e'' V)
    (h1 : b = l * (a.S / Forest.cap a.cfg j))
    (h2 : b' = l * (a.S / Forest.cap a.cfg j'))
    (b1 : 0 ≤ b) (b2 : b ≤ 1) (b3 : 0 ≤ b') (b4 : b' ≤ 1)
    (sz : h ≠ 0 → (2:ℝ)^h/Forest.cap a.cfg n ≤ 2/(2:ℝ)^r)
    (sz1 : h ≠ 0 → (2:ℝ)^h/Forest.cap a.cfg j ≤ 2/(2:ℝ)^r)
    (sz2 : h ≠ 0 → (2:ℝ)^h/Forest.cap a.cfg j' ≤ 2/(2:ℝ)^r) :
    (pot a d (w++[false])+pot a d (w++[true]))/2 ≤ pot a (d+1) w +
      fee h e' e'' (walk a d j (w++[false]) m') (walk a d j' (w++[true]) m'') b b' +
      (2*price a r+Real.log (1+a.S)*allowance a d.succ w q) := by
  have z := binary_gap a.sp.le hl (split_Z a d w h)
    (x₀:=fun t => X a (d+1) w (boundary T h t))
    (x:=fun t => X a d (w++[false]) (boundary T h t))
    (x':=fun t => X a d (w++[true]) (boundary T h t))
    (fun t _ => split_X a d w _) (by simp [X_zero,boundary,cut])
    (by simp [X_zero,boundary,cut])
    (fun t _ => left.X_range hu _ (min_le_left _ _))
    (fun t _ => rgt.X_range hv _ (min_le_left _ _))
    (blend_nn b1 b2 _ _ _) (blend_nn b3 b4 _ _ _)
    (left.equation h1 h) (rgt.equation h2 h)
  have a1 := (bins_contract h _).trans (left.noise_bound hu hq b1 b2)
  have a2 := (bins_contract h _).trans (rgt.noise_bound hv hq b3 b4)
  have key : (allowance a d (w++[false]) q+allowance a d (w++[true]) q)/2 ≤
      allowance a (d+1) w q := by
    unfold allowance
    rw [split_missing]
    push_cast
    linarith only [a.cfg.nn]
  have loss := mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (add_le_add a1 a2) (by norm_num : (0:ℝ) ≤ 2)).trans key)
    (Real.log_nonneg (le_add_of_nonneg_right a.sp.le))
  have x := (abs_le.mp (parent.cost hw strict sz)).1
  have y := (abs_le.mp (left.cost hu strict sz1)).2
  have t := (abs_le.mp (rgt.cost hv strict sz2)).2
  unfold GP at x y t
  unfold fee
  linarith only [z,loss,x,y,t]

end
end FlowShop.CurrentPaths.Joint.Survival
