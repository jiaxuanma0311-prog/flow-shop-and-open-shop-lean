import JointChildLaw
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {c : Config} {s l : ℝ} {w : Word} {d j k a : ℕ} {b : ℕ → Bool}
    {u : Test T} {step : Word → Clock T → Clock T} {e : Law (Clock T)}

theorem mark_pos (un : ∀ x t, 0 ≤ u x t) (h : Bin T) (zero : 0 ≤ budget u d w)
    (i : Clock T) : 0 ≤ marked u d w h i := by
  have ind0 (t) : 0 ≤ ind h i t := by unfold ind; split <;> norm_num
  refine add_nonneg ?_ (mul_nonneg zero (ind0 _))
  unfold gain
  apply sum_nonneg
  intro x _
  exact mul_nonneg ((uniform d w).nn _) (sum_nonneg fun t _ => mul_nonneg (ind0 t) (un _ _))

theorem vary {x y v z : Clock T → ℝ} (xn : ∀ i, 0 ≤ x i) (yn : ∀ i, 0 ≤ y i)
    (vn : ∀ i, 0 ≤ v i) (zn : ∀ i, 0 ≤ z i) :
    distance x y ≤ distance v z + 3*((∑ i, |v i - x i|)+(∑ i, |z i - y i|)) := by
  have h := sum_le_sum (s:=univ) (fun i _ => χ_lipschitz (xn i) (yn i) (vn i) (zn i))
  simp only [sum_add_distrib,← mul_sum] at h
  simp only [distance,abs_sub_comm (v _),abs_sub_comm (z _)]
  exact h

def actual (u : Test T) (H : Bins T) : ℕ → ℕ → Word → Word → ℝ
  | 0, _, _, _ => 0
  | _+1, 0, _, _ => 0
  | d+1, j+1, w, v =>
    distance (marked u d (w++[false]) (H v)) (marked u d (w++[true]) (H v)) +
      (actual u H d j (w++[false]) (false::v) + actual u H d (j+1) (w++[true]) (true::v))/2

def err (d : ℕ) (η m : ℝ) := 12*d*(d*(2*η)+m)
theorem combine_err {x y η : ℝ} (pos : 0 ≤ η) (n : ℕ) :
    3*(2*(n*(2*η)+x)+2*(n*(2*η)+y))+(err n η x+err n η y)/2 ≤
      err (n+1) η ((x+y)/2) := by
  unfold err
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg n) pos]

theorem grouped_error (step : Word → Clock T → Clock T) (adv : ∀ x t, t ≤ step x t)
    (un : ∀ x t, 0 ≤ u x t)
    (small : c.β ≤ 1/4) (H : Bins T) (e : Law (Clock T)) (v : Word)
    (below : Below u d w (emit step (grow c b d j w a) e) (cap c j)) :
    totalC step small H (grow c b d j w a) e v ≤ actual u H d j w v + err d c.η (budget u d w) := by
  induction d generalizing w j a e v with
  | zero => cases j <;> simp [grow,totalC,actual,err]
  | succ d ih =>
    cases j with
    | zero =>
      have pos := nonnegative _ _ _ _ _ _ adv below
      have en : 0 ≤ err (d+1) c.η (budget u (d+1) w) := by
        have := c.nn
        unfold err
        positivity
      simpa [totalC,grow,actual] using en
    | succ j =>
      let p := grow c b d j (w++[false]) (a+1)
      let q := grow c b d (j+1) (w++[true]) (a+1)
      let y := right c small e (Tree.run step p)
      obtain ⟨left,rgt⟩ := next_below small below
      have lft := ih e (false::v) left
      have rht := ih y (true::v) rgt
      have dn (z i g) (r : Below u d z (emit step (grow c b d i z (a+1)) g) (cap c i)) :
          ∑ t, |marked u d z (H v) t - law (finish g (Tree.run step (grow c b d i z (a+1)))) (H v) t| ≤
            2*(d*(2*c.η)+budget u d z) := by
        apply (node_error u d z step _ _ adv r (H v)).trans
        have dep := (growth b c d i z (a+1)).1
        gcongr
        · linarith [c.nn]
      have h := vary (law_nn (finish e (Tree.run step p)) (H v))
        (law_nn (finish y (Tree.run step q)) (H v))
        (mark_pos un (H v) (nonnegative _ _ _ _ _ _ adv left))
        (mark_pos un (H v) (nonnegative _ _ _ _ _ _ adv rgt))
      have diff := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (dn _ _ e left) (dn _ _ y rgt)) (by norm_num)))
      have sum := add_le_add diff (div_le_div_of_nonneg_right (add_le_add lft rht) (by norm_num : (0:ℝ) ≤ 2))
      rw [grow,totalC,actual,split_budget]
      apply sum.trans
      linarith only [combine_err (x:=budget u d (w++[false])) (y:=budget u d (w++[true])) c.nn d]
end
end FlowShop.CurrentPaths.Joint.Endpoints
